# Coordinates for block-diagonal permutations

Let `τ = blockDiagonalPermutation B S σ` permute the inner blocks of every outer block `g` of
`B` by `σ g` (module `BlockDiagonalStages`), and let `e = B.flattenBlockEquiv S`.

## Inversions

The set `inv(τ)` of Mœglin–Waldspurger (§I.1, printed p. 607), the pairs `k < k'` with
`τ k' < τ k` (`permutationInversions`), is the disjoint union of the sets `inv(σ g)`:

- `mem_blockDiagonal_inversions_iff`: `(e⟨i, a⟩, e⟨j, b⟩)` is an inversion of `τ` exactly
  when `i = j` and `(a, b)` is an inversion of `σ i`. Since `e` is lexicographic
  (`flattenBlockEquiv_lt_iff`) and `τ` keeps the outer index, pairs in different outer blocks
  keep their order.
- `prod_blockDiagonal_inversions`: a product over `inv(τ)` is the product over `g` of the
  products over `inv(σ g)`, through `(a, b) ↦ (e⟨g, a⟩, e⟨g, b⟩)`.
- `blockDiagonal_inv`: the inverse of `τ` is the block-diagonal permutation of the inverses.

## Integration coordinates

The intertwining integral of `τ` is taken over the scalar coordinates
`InversionCoordinates (B.flatten S) τ` of its inversion radical (module
`InversionIntegralCoordinates`): one coordinate for each inverted pair and each pair of
positions in the two blocks.

- `blockDiagonalInversionCoordinatesEquiv` identifies them with the disjoint union over `g` of
  the coordinates of the inner permutations `σ g`, through the bijection of inverted pairs
  and the equality of block sizes `blockDiagonalPermutedSize`.
- `blockDiagonalInversionCoordinateFunctions` reads a coordinate function separately in each
  outer block (`MeasurableEquiv.piCongrLeft`, then `MeasurableEquiv.piCurry`).
- `measurePreserving_blockDiagonalInversionCoordinateFunctions`: for a σ-finite measure `μ`
  on the field, the product measure on the fine coordinates is carried to the product over
  `g` of the product measures on the inner coordinates. It is the composite of the
  measure-preserving reindexing and the uncurrying of a product measure over a sigma type.

The statements and proofs follow the uniform case of segment reversals in the module
`SegmentReversalGeometry`, with arbitrary inner shapes and permutations.
