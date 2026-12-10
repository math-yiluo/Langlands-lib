# Proof of the reduction of step 2 of MW §I.8 (ii) for square-integrable blocks

Module `Langlands.Representation.NormalizedIntertwining.SquareIntegrableSegmentRangeReductionProof`.

## Statement

`squareIntegrableSegmentRangeReduction` proves `SquareIntegrableSegmentRangeReductionStatement`
(module `SquareIntegrableSegmentRangeReduction`): `SquareIntegrableSegmentRangeStatement` (module
`SquareIntegrableSegmentRange`) follows from `NormalizedCocycleStatement` (MW §I.1 (1)),
`TemperedHolomorphyStatement` (MW §I.1 (2)), `UnlinkedSpehPairStatement` (MW §I.6.3 (ii)) and
`LanglandsQuotientImageStatement` (MW §I.2 (1)).

## Proof

The proof follows the argument over arrangements of segment runs of the modules
`SegmentRunArrangement` to `SegmentRunRangeAssembly`, which reorganizes MW's claims (2)–(4)
(printed pp. 635–638) as a recursion over arrangements of the segment members into runs (items).

1. The blocks are irreducible, unitarizable and square-integrable, hence admissible
   (`Classification.TwoFactorCommutativity.isAdmissible_of_isIrreducible`).
2. `exists_itemPresentations` gives normalized presentations of the reversals of all items,
   regular at their source offsets.
3. For every block, `Classification.exists_segmentHead_unitaryMidpointBase_of_isSquareIntegrable`
   gives a segment `Δ i` of degree `n i + 1` with `π i` its irreducible head and a unitarizable
   supercuspidal `ρ i` representing its midpoint.
4. `segmentRange_of_swapMoves` (module `SegmentRunRangeAssembly`) applies with the segment data
   `spehSegmentData k t Δ ρ` (module `SegmentRunSpeh`), whose `k` and `top` are those required. Its
   exchange hypothesis is discharged by `segmentRunSwap_of_unlinked` (module `SegmentRunSwapDischarge`), with
   `w₁ = w'⁻¹` and hypothesis (a).
