# The merge move on the items invariant, with its holomorphy inputs

Module `Langlands.Representation.NormalizedIntertwining.SegmentRunMoves`.

The merge move of the combinatorial argument carries the items invariant, under hypothesis (a)
of the range statement at `t₀`.

## Declarations

- `itemTgtList_single`, `tgtList_merge_before`, `tgtList_merge_after`, `mem_itemTgtList_merge`:
  the order of the members before and after a merge `(i, lo, lo), (i, lo + 1, hi) ↦ (i, lo, hi)`.
- `segmentRunInvariant_merge`: for a merge `A → A'` of arrangements, the items invariant of `A` at
  `t₀` implies that of `A'`. Inputs: the cocycle relation, tempered holomorphy, irreducible
  admissible unitarizable square-integrable blocks, presentations `Qi x` of the item reversals
  regular at the source offsets, and hypothesis (a) for `w₁` at `t₀`. Proof:
  `segmentRunInvariant_sameSource` (module `SegmentRunMergeCase`), with the presentation of the member
  permutation from `exists_merge_YS` and the presentation `Z` from `exists_segLine_restricted`.
