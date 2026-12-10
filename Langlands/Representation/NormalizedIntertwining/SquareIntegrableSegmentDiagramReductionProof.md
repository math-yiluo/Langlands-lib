# Proof of the reduction of MW §I.8 (ii) for square-integrable blocks

Module `Langlands.Representation.NormalizedIntertwining.SquareIntegrableSegmentDiagramReductionProof`.

`squareIntegrableSegmentDiagramReduction` proves `SquareIntegrableSegmentDiagramReductionStatement`
(module `SquareIntegrableSegmentDiagramReduction`): `NormalizedCocycleStatement`,
`TemperedHolomorphyStatement`, `UnlinkedSpehPairStatement` and `LanglandsQuotientImageStatement`
imply `SquareIntegrableSegmentDiagramStatement`.

## Proof

Given the four statements `hcoc`, `htemp`, `hUnl`, `hL`:

1. `squareIntegrableSegmentRangeReduction` (module `SquareIntegrableSegmentRangeReductionProof`)
   applied to them gives the range equality of step 2, `SquareIntegrableSegmentRangeStatement`.
2. `squareIntegrableSegmentDiagram_of_range` (module `SquareIntegrableSegmentDiagramAssembly`)
   applied to `hcoc`, `htemp` and this range equality gives
   `SquareIntegrableSegmentDiagramStatement`. That module explains the assembly of the segment
   diagram: each square-integrable block is its own one-block refinement, the Library's analysis of
   the segment diagram applies, and the range equality of step 2 replaces the use of the
   square-integrable diagram in it.

`UnlinkedSpehPairStatement` and `LanglandsQuotientImageStatement` enter only through step 1.
