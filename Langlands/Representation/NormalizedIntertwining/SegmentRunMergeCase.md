# The merge move on the items invariant of arrangements

Module `Langlands.Representation.NormalizedIntertwining.SegmentRunMergeCase`.

Two arrangements with the same members in source order (for instance an item `(i, lo, lo)`
followed by `(i, lo + 1, hi)`, and the merged item `(i, lo, hi)`) have the same flattened source
datum. Their block-diagonal reversals differ by the member permutation
`arrPerm A' * (arrPerm A)⁻¹`. The general merge move `mergeMove_generic` then carries the items
invariant of `A` to that of `A'`.

## Declarations

- `perm_mul_heq`, `exists_perm_heq`: products of permutations along equal lengths.
- `arr_source_shape_eq`, `arr_source_blocks_heq`, `arr_source_param_heq`: arrangements with the
  same members in source order have the same flattened source shape, blocks and refined source
  parameters (`srcPerm_eq`, module `SegmentRunMergeData`).
- `arr_reversal_heq`: the reversal of `A'` is the reversal of `A` followed by the member
  permutation.
- `arr_reversalTarget_shape`, `arr_reversalTarget_blocks_heq`, `arr_reversalTarget_param_heq`:
  the target of the reversal of `A` is the datum `arrY A (w₁ δ)`.
- `arrNested_reversalEmb_heq`: the elements of the items invariant of `A` are the values of the
  reversal embedding `reversalEmb`, up to casts.
- `segmentRunMerge_heq`: the merge move between arrangements with the same members in source order,
  with the ranges stated up to casts. It is `mergeMove_generic` for the arrangement data.
- `segmentRunInvariant_sameSource`: the items invariant of `A` at `t₀` implies that of `A'`. The
  inputs are the cocycle relation, irreducible admissible blocks, normalized presentations
  `Qi x` of the item reversals regular at the source offsets, a restricted presentation of the
  member permutation along the segment parameters `t ∈ ℂ^m`, and a restricted presentation `Z` of
  `N(swapTau · arrY A, w₁ δ, ·)` regular at `t₀`.
