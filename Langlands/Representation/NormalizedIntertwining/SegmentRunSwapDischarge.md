# The exchange move for unlinked items

Module `Langlands.Representation.NormalizedIntertwining.SegmentRunSwapDischarge`.

The items invariant passes across the exchange of two adjacent items of different segments that
are not linked in the Speh segment datum `spehSegmentData`.

## Declarations

- `segmentRunSwap_of_unlinked`: under `NormalizedCocycleStatement`, `TemperedHolomorphyStatement`,
  `UnlinkedSpehPairStatement` and `LanglandsQuotientImageStatement`, for irreducible admissible
  unitarizable square-integrable blocks with segment heads `Δ i` and unitary midpoint bases
  `ρ i`, presentations `Qi x` of the item reversals regular at the source offsets, and hypothesis
  (a) for `w₁` at `t₀`: if `x`, `y` are not linked in `spehSegmentData k t₀ Δ ρ` and `x.1 ≠ y.1`,
  then the items invariant passes from `L ++ x :: y :: R` to `L ++ y :: x :: R`
  (`SegmentRunInvariantTransfer`). Proof: `segmentRunInvariant_swap` (module
  `SegmentRunSwapCase`) with `Q` from `exists_swapQ` (module `SegmentRunSwapFamilies`) and the
  pair polynomials from `arr_hasRefinedPairPolynomials` (module `SegmentRunHeads`).
  `exists_segLine_restricted` (module `SegmentRunHolomorphy`), applied to the permutation
  `swapTau · arrY A` for the arrangement `A = L ++ x :: y :: R`, supplies `Z`: a presentation of `N(swapTau · arrY A, w₁ δ, ·)` of the
  original datum restricted along `t ↦ w₁ λ(t)`, regular at `t₀` by (a). The regular point of
  the refined member exchange on the arrangement is not taken from this presentation: the proof
  of `segmentRunInvariant_swap` obtains it from `exists_holomorphic_refinedSwap` (module
  `SegmentRunSwapMove`).
