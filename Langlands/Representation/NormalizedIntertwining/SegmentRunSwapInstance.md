# The move along a permutation of items on the items invariant

Module `Langlands.Representation.NormalizedIntertwining.SegmentRunSwapInstance`.

For arrangements `A`, `A'` whose items are those of `A` permuted by `σ`, the items invariant of
`A` (module `SegmentRunInvariant`, for the permutation `arrY A` of the datum `w₁ (δ, λ)`) implies that
of `A'`, given the inputs of the swap move.

## Declarations

- `refinedPermutation_heq_of_eq`: refined permutations along equal refinements.
- `SegmentRunInvariantTransfer`: the items invariant of `A` at `t₀` implies that of `A'`.
- `swapTau`: the member permutation `arrPerm A' * (arrPerm A)⁻¹` of the move, on the datum
  `arrY A (w₁ (δ, λ))`.
- `segmentRunInvariant_move`: `SegmentRunInvariantTransfer` holds under these hypotheses: the cocycle
  relation; irreducible, admissible, square-integrable blocks; a full normalized presentation
  `P₀` of the refined permutation of `σ`, regular at the refined parameter of the item centres
  at some point; the pair-polynomial factorization `HasRefinedPairPolynomials` of the item
  images; a normalized presentation `Q` of `N(σ, J, ·)` on the item images, regular at the item
  centres at `t₀` with surjective value; and a restricted normalized presentation `Z` of
  `N(swapTau · arrY A, w₁ δ, ·)`, regular at `t₀`. Proof: `swapMove_generic` (module
  `SegmentRunSwapGeneric`) for the arrangement data, with the ranges converted by
  `arr_target_heq` and `refinementTargetEquiv_localImage_heq` (module `SegmentRunSwap`), and the
  presentation transported along `arrY_move`.
