#!/usr/bin/env python3
"""Set Cover Blitz - exact minimum set cover solver.

Reads every ``<id>.in`` file from the input directory (default ``/input``,
overridable with the ``MAKEFUN_INPUT_DIR`` environment variable or a first
command-line argument) and writes the matching ``<id>.out`` file to the
output directory (default ``/output``, overridable with
``MAKEFUN_OUTPUT_DIR`` or a second command-line argument).  For local
testing the arguments may also point at single files.

Input format: first integer T (number of instances).  Each instance is
``U M`` followed by M subsets, each given as ``k e1 e2 ... ek`` with
elements in ``0..U-1``.  For every instance we output, on its own line,
the minimum number of subsets whose union is the whole universe, or -1
when some element belongs to no subset.

Algorithm (exact, bitmask based):
  * subsets are Python int bitmasks; empty, duplicate and dominated
    subsets are discarded;
  * root reductions: essential elements (covered by a single subset, so
    that subset is forced) and implied elements (every subset covering
    some other element also covers this one, so it needs no separate
    attention) are applied to a fixpoint;
  * an upper bound comes from plain and rarity-weighted greedy
    covering, a two-for-one swap improvement, deterministic
    randomised-greedy restarts and ruin-and-recreate local improvement;
  * a lower bound comes from element packing (elements no two of which
    share a subset each need their own subset) and from
    ceil(uncovered / largest subset);
  * if the bounds meet, that value is optimal; otherwise a decision
    search ("can the rest be covered with k subsets?") starting at
    k = upper-1 and descending proves the optimum.  It branches on the
    uncovered element with the fewest covering subsets and prunes with
    the sum of the k largest subset gains on the uncovered mask, an
    element-packing bound, dominance pruning between sibling branches,
    and a transposition table of failed (mask, k) states.  Subset gains
    for all subsets at once come from byte-sliced lookup tables that
    pack one gain counter per subset into a single big integer (SWAR),
    so a node's gains cost a handful of big-int additions.
"""

import math
import os
import random
import sys
import time

START = time.monotonic()
# Overall soft budget inside the per-test time cap.  Heuristic polishing
# and, as a last resort, an over-long exact proof are cut off against
# deadlines derived from this so that an answer (the best cover found)
# is always produced instead of running into the hard cap.
SOFT_BUDGET = 1.50


class _Timeout(Exception):
    """Raised when a proof exceeds its deadline; caller falls back."""


_ZERO_TABLE = [0] * 256


def bits(mask):
    """Yield indices of set bits in mask."""
    while mask:
        low = mask & -mask
        yield low.bit_length() - 1
        mask ^= low


class Instance:
    """One reduced set-cover instance plus its exact solver."""

    __slots__ = ("sets", "elem_sets", "conflict", "target", "forced",
                 "max_cover", "failed", "order", "pack_order", "tables",
                 "gain_bytes", "nodes", "deadline")

    def __init__(self, universe, raw_masks):
        self.forced = 0
        target = (1 << universe) - 1 if universe else 0
        masks = [m & target for m in raw_masks if m & target]
        # Root reductions to a fixpoint.
        while True:
            masks = self._prune_dominated(masks, target)
            if not target:
                break
            cover_count = [0] * universe
            only_set = [-1] * universe
            for idx, m in enumerate(masks):
                for e in bits(m & target):
                    cover_count[e] += 1
                    only_set[e] = idx
            essential = set()
            for e in bits(target):
                if cover_count[e] == 1:
                    essential.add(only_set[e])
            if essential:
                for idx in essential:
                    target &= ~masks[idx]
                self.forced += len(essential)
                masks = [m for i, m in enumerate(masks)
                         if i not in essential and m & target]
                continue
            implied = self._implied_elements(masks, target, universe)
            if implied:
                target &= ~implied
                masks = [m for m in masks if m & target]
                continue
            break
        # Compress to the surviving elements and relabel them by
        # ascending frequency (then ascending conflict size).  Element
        # frequencies never change during the search -- a used subset
        # would already have covered the element -- so the lowest set
        # bit of an uncovered mask is always a fewest-covering-subsets
        # branch element, and greedy packing can also just take lowest
        # bits first.
        raw_sets = [m & target for m in masks if m & target]
        freq = [0] * universe
        conflict_size = [0] * universe
        for m in raw_sets:
            for e in bits(m):
                freq[e] += 1
        for m in raw_sets:
            size = m.bit_count()
            for e in bits(m):
                if size > conflict_size[e]:
                    conflict_size[e] = size
        elems = sorted(bits(target),
                       key=lambda e: (freq[e], conflict_size[e]))
        relabel = {old: new for new, old in enumerate(elems)}
        size = len(elems)
        self.target = (1 << size) - 1 if size else 0
        remapped = []
        for m in raw_sets:
            new_mask = 0
            for e in bits(m):
                new_mask |= 1 << relabel[e]
            remapped.append(new_mask)
        self.sets = tuple(remapped)
        self.max_cover = max((m.bit_count() for m in self.sets), default=0)
        elem_sets = [[] for _ in range(size)]
        for idx, m in enumerate(self.sets):
            for e in bits(m):
                elem_sets[e].append(idx)
        self.elem_sets = [tuple(x) for x in elem_sets]
        # conflict[e]: elements that can share a subset with e.
        self.conflict = [0] * size
        for e in range(size):
            union = 0
            for idx in self.elem_sets[e]:
                union |= self.sets[idx]
            self.conflict[e] = union
        self.failed = {}
        self.nodes = 0
        self.deadline = START + SOFT_BUDGET
        self.order = tuple(range(size))
        self.pack_order = tuple(range(size))
        # SWAR gain tables: expanded[e] has byte j = 1 iff subset j
        # contains e, so summing expanded[e] over uncovered e packs
        # every subset's gain into one byte of a big integer.  Tables
        # are sliced by byte of the uncovered mask for O(U/8) lookups,
        # padded to five slices (U <= 40) for an unrolled fast path.
        expanded = [0] * size
        for idx, m in enumerate(self.sets):
            bit = 1 << (8 * idx)
            for e in bits(m):
                expanded[e] |= bit
        self.gain_bytes = max(1, len(self.sets))
        self.tables = []
        for byte_pos in range((size + 7) // 8):
            table = [0] * 256
            base = byte_pos * 8
            for value in range(1, 256):
                low = value & -value
                elem = base + low.bit_length() - 1
                add = expanded[elem] if elem < size else 0
                table[value] = table[value ^ low] + add
            self.tables.append(table)
        while len(self.tables) < 5:
            self.tables.append(_ZERO_TABLE)
        self.tables = tuple(self.tables)

    def gains(self, uncovered):
        """Bytes object: gains()[j] = |subset j intersect uncovered|."""
        tables = self.tables
        if len(tables) == 5:
            total = (tables[0][uncovered & 255]
                     + tables[1][(uncovered >> 8) & 255]
                     + tables[2][(uncovered >> 16) & 255]
                     + tables[3][(uncovered >> 24) & 255]
                     + tables[4][(uncovered >> 32) & 255])
        else:
            total = 0
            for byte_pos in range(len(tables)):
                total += tables[byte_pos][
                    (uncovered >> (8 * byte_pos)) & 255]
        return total.to_bytes(self.gain_bytes, "little")

    @staticmethod
    def _prune_dominated(masks, target):
        """Drop empty/duplicate masks and masks contained in another."""
        uniq = list({m & target for m in masks if m & target})
        uniq.sort(key=lambda m: -m.bit_count())
        kept = []
        for m in uniq:
            for big in kept:
                if m | big == big:  # m subset of big
                    break
            else:
                kept.append(m)
        return kept

    @staticmethod
    def _implied_elements(masks, target, universe):
        """Elements automatically covered whenever some other element is.

        Element b is implied by a != b when every subset containing a
        also contains b.  Among mutually implying elements (identical
        covering families) only the smallest index is kept.
        """
        family = [0] * universe  # bitmask over subset indices (<= 64)
        for idx, m in enumerate(masks):
            for e in bits(m & target):
                family[e] |= 1 << idx
        elems = list(bits(target))
        implied = 0
        for b in elems:
            fb = family[b]
            for a in elems:
                if a == b:
                    continue
                fa = family[a]
                if fa and fa | fb == fb and (fa != fb or a < b):
                    implied |= 1 << b
                    break
        return implied

    # ---------------- bounds ----------------

    def packing_bound(self, uncovered):
        """Greedy maximal packing of pairwise incompatible elements."""
        best = 0
        # A few deterministic element orders; take the largest packing.
        elems = list(bits(uncovered))
        orders = (
            sorted(elems, key=lambda e: (self.conflict[e] & uncovered).bit_count()),
            elems,
            elems[::-1],
        )
        for order in orders:
            cand = uncovered
            count = 0
            for e in order:
                if cand >> e & 1:
                    count += 1
                    cand &= ~self.conflict[e]
                    if not cand:
                        break
            if count > best:
                best = count
        if self.max_cover:
            ceil_bound = -(-uncovered.bit_count() // self.max_cover)
            if ceil_bound > best:
                best = ceil_bound
        if uncovered == self.target and self.sets:
            # Top-k bound: even the k largest subsets together must
            # reach every element.
            need = uncovered.bit_count()
            running = 0
            for rank, size in enumerate(
                    sorted((m.bit_count() for m in self.sets),
                           reverse=True), 1):
                running += size
                if running >= need:
                    if rank > best:
                        best = rank
                    break
            # Fractional packing bound: weights 1/freq(e), scaled so
            # every subset's weight sum is at most 1, are dual feasible
            # for the covering LP, so their total lower-bounds it.
            inv = [0.0] * len(self.elem_sets)
            total_inv = 0.0
            for e in bits(uncovered):
                freq = len(self.elem_sets[e])
                if freq:
                    inv[e] = 1.0 / freq
                    total_inv += inv[e]
            worst = 0.0
            for m in self.sets:
                weight = 0.0
                for e in bits(m):
                    weight += inv[e]
                if weight > worst:
                    worst = weight
            if worst > 0:
                frac = math.ceil(total_inv / worst - 1e-9)
                if frac > best:
                    best = frac
        return best

    def greedy(self, rng=None, sharpness=0):
        """Greedy cover of the target; returns list of subset indices."""
        uncovered = self.target
        chosen = []
        sets = self.sets
        while uncovered:
            gains = self.gains(uncovered)
            if not max(gains):
                break  # uncoverable remainder; caller reports -1 first
            if rng is None:
                pick = gains.index(max(gains))
            else:
                # Random choice among near-best gains; `sharpness`
                # controls how close to the best gain a pick must be.
                best_gain = max(gains)
                floor = best_gain - sharpness
                cand = [i for i, g in enumerate(gains) if g >= floor and g]
                pick = rng.choice(cand)
            chosen.append(pick)
            uncovered &= ~sets[pick]
        return self._strip_redundant(chosen)

    def _strip_redundant(self, chosen):
        """Remove subsets whose elements are all covered elsewhere."""
        chosen = list(chosen)
        i = 0
        while i < len(chosen):
            rest = 0
            for j, idx in enumerate(chosen):
                if j != i:
                    rest |= self.sets[idx]
            if rest & self.target == self.target:
                chosen.pop(i)
            else:
                i += 1
        return chosen

    def _refill(self, chosen):
        """Greedily complete a partial cover, then strip redundancy."""
        uncovered = self.target
        for idx in chosen:
            uncovered &= ~self.sets[idx]
        chosen = list(chosen)
        while uncovered:
            gains = self.gains(uncovered)
            pick = gains.index(max(gains))
            chosen.append(pick)
            uncovered &= ~self.sets[pick]
        return self._strip_redundant(chosen)

    def rarity_greedy(self):
        """Greedy by rarity weight: prefer subsets covering rare elements.

        Scores are maintained incrementally: when an element becomes
        covered, its weight is subtracted from every subset containing
        it, so the whole run costs O(total subset size) updates.
        """
        weights = [1.0 / len(self.elem_sets[e]) if self.elem_sets[e]
                   else 0.0 for e in range(len(self.elem_sets))]
        scores = [0.0] * len(self.sets)
        for idx, m in enumerate(self.sets):
            total = 0.0
            for e in bits(m):
                total += weights[e]
            scores[idx] = total
        uncovered = self.target
        chosen = []
        while uncovered:
            pick = max(range(len(self.sets)), key=scores.__getitem__)
            if scores[pick] <= 0:
                break  # uncoverable remainder; caller reports -1 first
            chosen.append(pick)
            newly = self.sets[pick] & uncovered
            uncovered &= ~self.sets[pick]
            for e in bits(newly):
                weight = weights[e]
                for idx in self.elem_sets[e]:
                    scores[idx] -= weight
        return self._strip_redundant(chosen)

    def swap_improve(self, chosen):
        """Replace two chosen subsets by one whenever that still covers."""
        chosen = list(chosen)
        improved = True
        while improved and len(chosen) >= 2:
            improved = False
            counts = [0] * len(self.elem_sets)
            for idx in chosen:
                for e in bits(self.sets[idx]):
                    counts[e] += 1
            chosen_set = set(chosen)
            for i in range(len(chosen)):
                for j in range(i + 1, len(chosen)):
                    first, second = self.sets[chosen[i]], self.sets[chosen[j]]
                    # Elements only these two chosen subsets cover.
                    need = 0
                    for e in bits(first | second):
                        coverers = ((first >> e) & 1) + ((second >> e) & 1)
                        if counts[e] == coverers:
                            need |= 1 << e
                    for idx, m in enumerate(self.sets):
                        if idx not in chosen_set and need | m == m:
                            chosen = [c for t, c in enumerate(chosen)
                                      if t != i and t != j] + [idx]
                            chosen = self._strip_redundant(chosen)
                            improved = True
                            break
                    if improved:
                        break
                if improved:
                    break
        return chosen

    def upper_bound(self, lower, effort):
        """Best cover size found heuristically (never below `lower`)."""
        best = min(self.greedy(), self.rarity_greedy(), key=len)
        best = self.swap_improve(best)
        if len(best) <= lower:
            return len(best)
        rng = random.Random(0x5EED + self.target + len(self.sets))
        deadline = min(START + SOFT_BUDGET,
                       time.monotonic() + effort)
        rounds = 0
        while time.monotonic() < deadline and rounds < 4000:
            rounds += 1
            cand = self.greedy(rng, sharpness=rng.choice((0, 1, 1, 2, 3)))
            if len(cand) <= len(best):
                cand = self.swap_improve(cand)
            if len(cand) < len(best):
                best = cand
                if len(best) <= lower:
                    return len(best)
            # Ruin and recreate: drop 2-3 subsets of the incumbent.
            if len(best) >= 3:
                drop = set(rng.sample(range(len(best)),
                                      min(len(best) - 1, rng.choice((2, 2, 3)))))
                cand = self._refill([s for i, s in enumerate(best)
                                     if i not in drop])
                if len(cand) < len(best):
                    best = cand
                    if len(best) <= lower:
                        return len(best)
        return len(best)

    # ---------------- exact search ----------------

    def can_cover(self, uncovered, k):
        """Decision problem: cover `uncovered` with at most k subsets."""
        if not uncovered:
            return True
        if k <= 0:
            return False
        if self.failed.get(uncovered, -1) >= k:
            return False
        self.nodes += 1
        if self.nodes & 1023 == 1 and time.monotonic() > self.deadline:
            raise _Timeout
        # Gain bound: the k subsets taken must together reach every
        # uncovered element.  Deep in the tree (small k) the sum of the
        # k largest gains is worth its sorting cost; near the root the
        # cheaper k * max-gain form prunes almost as much.
        gains = self.gains(uncovered)
        need = uncovered.bit_count()
        if k <= 3:
            bound_ok = sum(sorted(gains, reverse=True)[:k]) >= need
        else:
            bound_ok = max(gains) * k >= need
        if not bound_ok:
            self.failed[uncovered] = k
            return False
        # Packing bound: greedily take lowest-bit (rarest) elements
        # that pairwise share no subset; each needs its own subset.
        cand = uncovered
        count = 0
        conflict = self.conflict
        while cand:
            count += 1
            if count > k:
                self.failed[uncovered] = k
                return False
            cand &= ~conflict[(cand & -cand).bit_length() - 1]
        # Branch on the rarest uncovered element (lowest set bit after
        # relabelling); one of its covering subsets must be taken.
        # Best gain first, dropping duplicates and candidates dominated
        # by a sibling branch.
        branch = (uncovered & -uncovered).bit_length() - 1
        sets = self.sets
        cands = list({sets[idx] & uncovered
                      for idx in self.elem_sets[branch]})
        cands.sort(key=int.bit_count, reverse=True)
        kept = []
        for gain_mask in cands:
            for other in kept:
                if gain_mask | other == other:
                    break
            else:
                kept.append(gain_mask)
        for gain_mask in kept:
            if self.can_cover(uncovered & ~gain_mask, k - 1):
                return True
        if self.failed.get(uncovered, -1) < k:
            self.failed[uncovered] = k
        return False

    def solve(self, effort, deadline=None):
        if not self.target:
            return self.forced
        if deadline is not None:
            self.deadline = deadline
        if time.monotonic() > self.deadline:
            # Out of budget: still answer with the best heuristic cover.
            best = min(self.greedy(), self.rarity_greedy(), key=len)
            return self.forced + len(self.swap_improve(best))
        lower = self.packing_bound(self.target)
        upper = self.upper_bound(lower, effort)
        best = upper
        try:
            # Descend from upper-1: a single refutation proves the
            # incumbent optimal, and successes only get easier.
            for k in range(upper - 1, lower - 1, -1):
                if self.can_cover(self.target, k):
                    best = k
                else:
                    break
        except _Timeout:
            pass  # fall back to the best cover actually found
        return self.forced + best


def solve_instance(universe, masks, effort, deadline=None):
    if universe == 0:
        return 0
    full = (1 << universe) - 1
    union = 0
    for m in masks:
        union |= m
    if union & full != full:
        return -1
    return Instance(universe, masks).solve(effort, deadline)


def solve_text(data):
    """Solve all instances in one input file's bytes; return output text."""
    nums = list(map(int, data.split()))
    if not nums:
        return ""
    pos = 0
    total = nums[pos]
    pos += 1
    instances = []
    for _ in range(total):
        if pos + 1 >= len(nums):
            break
        universe, count = nums[pos], nums[pos + 1]
        pos += 2
        masks = []
        for _ in range(count):
            if pos >= len(nums):
                break
            k = nums[pos]
            pos += 1
            mask = 0
            for e in nums[pos:pos + k]:
                if 0 <= e < universe:
                    mask |= 1 << e
            pos += k
            masks.append(mask)
        instances.append((universe, masks))
    answers = []
    cache = {}
    budget_end = START + SOFT_BUDGET
    for index, (universe, masks) in enumerate(instances):
        key = (universe, tuple(sorted(set(masks))))
        if key in cache:
            answers.append(str(cache[key]))
            continue
        remaining = len(instances) - index
        now = time.monotonic()
        # Share the heuristic budget across instances, and cap one
        # instance's proof at a few fair shares of the remaining time
        # so a single monster cannot starve the rest of the file.
        effort = 0.10 / max(1, total) if total > 8 else 0.04
        fair = max(0.0, budget_end - now) / remaining
        deadline = min(budget_end, now + max(0.04, 3.0 * fair))
        answer = solve_instance(universe, masks, effort, deadline)
        cache[key] = answer
        answers.append(str(answer))
    return "\n".join(answers) + ("\n" if answers else "")


def main(argv):
    in_path = argv[1] if len(argv) > 1 else os.environ.get(
        "MAKEFUN_INPUT_DIR", "/input")
    out_path = argv[2] if len(argv) > 2 else os.environ.get(
        "MAKEFUN_OUTPUT_DIR", "/output")
    if os.path.isfile(in_path):
        with open(in_path, "rb") as fh:
            result = solve_text(fh.read())
        if os.path.isdir(out_path):
            stem = os.path.splitext(os.path.basename(in_path))[0]
            out_path = os.path.join(out_path, stem + ".out")
        parent = os.path.dirname(out_path)
        if parent:
            os.makedirs(parent, exist_ok=True)
        with open(out_path, "w") as fh:
            fh.write(result)
        return 0
    os.makedirs(out_path, exist_ok=True)
    for name in sorted(os.listdir(in_path)):
        if not name.endswith(".in"):
            continue
        with open(os.path.join(in_path, name), "rb") as fh:
            result = solve_text(fh.read())
        stem = name[:-3]
        with open(os.path.join(out_path, stem + ".out"), "w") as fh:
            fh.write(result)
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
