# Set Cover Blitz

[![make.fun bounty](https://make.fun/badge/u-bryanphan-set-cover-blitz-minimum-subsets-in-least-bce0e499.svg)](https://make.fun/bounties/u-bryanphan-set-cover-blitz-minimum-subsets-in-least-bce0e499?utm_source=github&utm_medium=readme&utm_campaign=set-cover-blitz-20261224)
[![rank](https://make.fun/badge/u-bryanphan-set-cover-blitz-minimum-subsets-in-least-bce0e499/jephanz/set-cover-blitz-20261224/rank.svg)](https://make.fun/bounties/u-bryanphan-set-cover-blitz-minimum-subsets-in-least-bce0e499/leaderboard?utm_source=github&utm_medium=readme&utm_campaign=set-cover-blitz-20261224)
[![reward](https://make.fun/badge/u-bryanphan-set-cover-blitz-minimum-subsets-in-least-bce0e499/jephanz/set-cover-blitz-20261224/reward.svg)](https://make.fun/bounties/u-bryanphan-set-cover-blitz-minimum-subsets-in-least-bce0e499/leaderboard?utm_source=github&utm_medium=readme&utm_campaign=set-cover-blitz-20261224)

Exact minimum set cover solver for the
[Set Cover Blitz bounty](https://make.fun/bounties/u-bryanphan-set-cover-blitz-minimum-subsets-in-least-bce0e499?utm_source=github&utm_medium=readme&utm_campaign=set-cover-blitz-20261224)
on make.fun — see the
[leaderboard](https://make.fun/bounties/u-bryanphan-set-cover-blitz-minimum-subsets-in-least-bce0e499/leaderboard?utm_source=github&utm_medium=readme&utm_campaign=set-cover-blitz-20261224).

## Problem

Each test file holds `T` instances (up to 64). An instance gives a
universe of `U` elements (`1..40`) and `M` subsets (`1..64`), each
written as `k e1 e2 ... ek`. For every instance the solver prints, on
its own line, the minimum number of subsets whose union is the whole
universe, or `-1` when some element belongs to no subset.

## Algorithm

Subsets are Python integer bitmasks, and the solver is exact:

- **Reductions** — empty, duplicate and dominated subsets are dropped;
  essential elements (covered by a single subset, which is therefore
  forced) and implied elements (covered whenever some other element
  is) are applied to a fixpoint. Surviving elements are relabelled by
  ascending frequency, so the lowest set bit of an uncovered mask is
  always a rarest-element branch choice.
- **Upper bound** — plain greedy, rarity-weighted greedy (preferring
  subsets that cover rare elements, with incrementally maintained
  scores), a two-for-one swap improvement, plus deterministic
  randomised-greedy restarts and ruin-and-recreate within a small
  time slice.
- **Lower bounds** — element packing (elements no two of which share a
  subset each need their own subset), the top-k subset-size bound, and
  a fractional-packing (LP dual) bound from inverse-frequency weights.
- **Exact search** — if the bounds do not meet, a decision search
  ("can the rest be covered with k subsets?") descends from
  `upper - 1`. It branches on the rarest uncovered element, prunes
  with the sum of the k largest subset gains on the uncovered mask
  (or `k * max gain` near the root), an element-packing bound,
  dominance pruning between sibling branches, and a transposition
  table of failed `(mask, k)` states. Subset gains for all subsets at
  once come from byte-sliced lookup tables that pack one gain counter
  per subset into a single big integer (SWAR), so a node's gains cost
  a handful of big-integer additions. A soft time budget guards the
  per-test cap: in the worst case the best cover actually found is
  reported instead of overrunning.

## Running

Python 3.13, standard library only:

```sh
python3 -P -s main.py
```

This reads every `<id>.in` file from `/input` (override with the
`MAKEFUN_INPUT_DIR` environment variable or a first argument) and
writes the matching `<id>.out` file to `/output` (override with
`MAKEFUN_OUTPUT_DIR` or a second argument). For local testing the
arguments may also point at single files:

```sh
python3 -P -s main.py test.in test.out
```

## License

MIT — see [LICENSE](LICENSE).

---

Built for [make.fun](https://make.fun?utm_source=github&utm_medium=readme&utm_campaign=set-cover-blitz-20261224) by JepHanz.
