# The end of the recursion: the full segments

Module `Langlands.Representation.NormalizedIntertwining.SegmentRunEnd`.

For the arrangement `endArr` of the full segments in their order, the item images are the blocks
`J` of the segments, the arrangement embedding is the factorization of the segment reversal `w`,
and the items invariant gives the equality of the ranges of `N(w, ρ)` and `N(w w', π')` at `t₀`
(`endRange_eq`).

## Declarations

- `finSigmaFinEquiv_symm_cast`, `finSigmaFinEquiv_cast`: compatibility of `finSigmaFinEquiv` with
  equal reindexings of the blocks.
- `endArr` (with `endArr_length`, `endArr_get`, `isArrangement_endArr`,
  `endArr_refinement_length`, `endArr_position_cast`, `endArr_get_fst`, `endArr_get_lo`,
  `endArr_get_hi`, `memberEquiv_endArr`, `srcPosition_endArr`): the arrangement of the full
  segments `(i, 0, k i)` in their order.
- `arrPerm_endArr`: its member positions are the segment reversal `segmentReversal k`.
- `srcPerm_endArr`: its source positions are the segment order.
- `arrY_endArr`: for `w₁ = w'⁻¹`, `arrY endArr = segmentReversal k · w'`.
- `endRange_value`: under the items invariant of `endArr`, the values at `t₀` of `N(w w', π')`
  take values in, and cover, the image of the reversal embedding of the full segments. The
  invariant's presentation and the presentation of `N(w w', π')` have the same value at `t₀`
  (`restrictedNormalizedValue_unique` of `SquareIntegrableRefinement`: two values at the same
  point of a restricted normalized family coincide).
- `endRange_reversal`: the values at `t₀` of `N(w, ρ)` take values in, and cover, the image of
  the reversal embedding of the full segments. `N(w, ρ)` is the block-diagonal reversal of the
  full segments. `exists_blockDiagonal_regular` gives a full presentation of it regular at the
  refined parameter of the item centres at `t₀`. Its affine restriction, transported to `ρ`
  (`exists_restrictedPresentation_heq`), is regular at `t₀` and has the given value there
  (`restrictedNormalizedValue_unique`). By `RationalFamily.value_affineRestrict` this value is
  the value of the full presentation at the image point, which factors through the embedding of
  the induced images of the inner values after the induced quotient map
  (`blockDiagonal_value_localImage`, module `RefinedLocalImage`). Surjectivity of the quotient
  map (`localImageQuotMap_surjective`) gives the covering.
- `endRange_eq`: under the items invariant of `endArr`, `N(w, ρ)` and `N(w w', π')` have the same
  range at `t₀`, pointwise in `inducedEval`.
