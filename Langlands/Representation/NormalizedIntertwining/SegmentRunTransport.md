# Arrangements related by a permutation of their items

Module `Langlands.Representation.NormalizedIntertwining.SegmentRunTransport`.

If the items of an arrangement `A'` are those of `A` permuted by `σ` (`A'[i] = A[σ⁻¹ i]`),
every datum of `A'` built item by item is the `σ`-permuted datum of `A`: the coarse shapes are
equal, and the refinements, blocks, offsets, rational families and centres agree up to that
equality (`HEq`). The exchange of two adjacent items is the basic instance.

## Declarations

- `heq_app_of_eq`, `itemwise_heq`: item-wise data of `A'` are the `σ`-permuted item-wise data
  of `A`.
- `arrShape_eq_permuted`: the coarse shape of `A'` is the `σ`-permuted coarse shape of `A`.
- `permutedShape_itemShape`: reversing the members of an item does not change its uniform
  shape.
- `arrTargetRefinement_eq`, `arrTargetBlocks_heq`: the refinement and blocks of the reversed
  items are those of the items.
- `flattened_heq_of_refinement_eq`, `flatParameter_heq_of_refinement_eq`,
  `arrTarget_flattened_heq`, `arrTarget_flatParameter_heq`: flattened blocks and flattened
  parameters along equal refinements.
- `swap_length`, `swapPerm`, `swap_get`: for `A = L ++ x :: y :: R` and
  `A' = L ++ y :: x :: R`, the transposition `swapPerm` of the positions of `x` and `y`
  satisfies `A'[i] = A[swapPerm⁻¹ i]`.
