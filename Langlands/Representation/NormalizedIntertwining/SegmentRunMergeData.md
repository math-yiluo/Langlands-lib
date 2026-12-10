# The source datum of an arrangement

Module `Langlands.Representation.NormalizedIntertwining.SegmentRunMergeData`.

Before the reversal of its items, an arrangement lists the members of every item in the order of
the segment: position `r` of the item `(i, lo, hi)` holds the member `lo + r`. The flattened
source datum is the segment datum permuted by `srcPerm`, and the block-diagonal reversal of the
items is `arrPerm * srcPerm⁻¹` in segment positions. Two arrangements with the same list of
members in source order have the same `srcPerm`. An example is an item `(i, lo, lo)` followed by
`(i, lo + 1, hi)`, and the merged item `(i, lo, hi)`.

## Declarations

- `ofFn_finSigmaFinEquiv_symm`, `ofFn_flattenBlockEquiv_symm`: listing a function on the
  positions of a flattened shape in order is listing it block after block.
- `ofFn_apply_eq_of_ofFn_eq`: functions with equal lists of values agree after the cast of
  their domains.
- `itemSrcList`: the members of an item in the order of the segment.
- `srcPosition` (with `srcPosition_eq_arrPosition`, `srcPosition_flattenBlockEquiv`,
  `srcPosition_fst`, `ofFn_srcPosition`): the positions of the flattened source arrangement as
  segment positions; position `r` of item `g` holds `lo + r`, and the list of members is the
  concatenation of the item lists.
- `srcPerm`, `srcPerm_spec`: the permutation of the segment positions that puts at every
  position of the flattened source arrangement its member there.
- `blockDiagonalPermutation_arr_heq`: the block-diagonal reversal of the items is
  `arrPerm * srcPerm⁻¹` in segment positions.
- `srcPerm_eq`: arrangements with the same members in source order have the same source
  permutation.
- `srcShape_eq`, `srcBlocks_heq`, `srcParam_heq`: the flattened source shape, blocks and refined
  source parameters of an arrangement are the segment data permuted by `srcPerm`.
- `itemSrcList_merge`, `flatten_itemSrcList_merge`: a merge keeps the members in source order.
