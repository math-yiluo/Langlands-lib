# The items invariant along reachable arrangements

Module `Langlands.Representation.NormalizedIntertwining.SegmentRunReachable`.

An arrangement is determined by the validity of its items and by the list of its members in
source order, which must list every member exactly once (`isArrangement_iff`). Moves of the
combinatorial argument (module `SegmentRunCombinatorics`) keep that list up to order, so they keep
arrangements (`SegmentData.Move.isArrangement`). The items invariant is carried along reachable
arrangements by any family of moves on it (`segmentRunInvariant_of_reachable`).

## Declarations

- `srcMap`, `ofFn_srcMap`, `memberMap_eq_srcMap`: the member at position `r` of item `g` in
  source order; listing it gives the concatenation of `itemSrcList` over the items, and
  `memberMap` is `srcMap` after the reversal of every item.
- `isArrangement_iff`: `A` is an arrangement if and only if its items are valid
  (`lo ≤ hi ≤ k i`) and the concatenation of the source lists of its items has no duplicates and
  contains every member `(i, j)`, `j ≤ k i`.
- `SegmentData.Move.isArrangement`: a merge keeps the concatenated source list
  (`flatten_itemSrcList_merge`); a swap permutes it. Hence moves keep arrangements.
- `segmentRunInvariant_of_reachable`: if every move between arrangements carries the items invariant
  (`SegmentRunInvariantTransfer`), then the items invariant at `A₀` gives the items invariant at every
  arrangement reachable from `A₀`. Induction on `Relation.ReflTransGen`.
