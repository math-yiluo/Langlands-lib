# MW §I.8 (ii) for square-integrable blocks from the range equality of step 2

Module `Langlands.Representation.NormalizedIntertwining.SquareIntegrableSegmentDiagramAssembly`.

## Statement

`squareIntegrableSegmentDiagram_of_range` proves `SquareIntegrableSegmentDiagramStatement`
(module `GenericSegmentInputs`; Mœglin–Waldspurger, *Le spectre résiduel de GL(n)* (1989), §I.8,
Lemma (ii), printed pp. 633–638) from `NormalizedCocycleStatement` (MW §I.1 (1)),
`TemperedHolomorphyStatement` (MW §I.1 (2)) and the range equality of step 2 of MW's proof,
`SquareIntegrableSegmentRangeStatement` (module `SquareIntegrableSegmentRange`), taken as
hypotheses.

## Proof

The Library's analysis of the segment diagram (module `GenericSegmentDiagramInputsProof`) is
written for blocks `π_i ≅ δ_{i,1}[v_{i,1}] × ⋯` refined into square-integrable factors with
`|v| < 1/2`. A square-integrable block is its own refinement with one factor and exponent `0`
(module `OneBlockRefinement`: `oneBlock_sum`, `oneBlock_offsets` for the size and exponent
conditions with `ε = 1`, and `nonempty_iso_oneBlock` for the isomorphism of `π_i` with the
product induced from the single block `π_i` with exponent zero).

- Square-integrable irreducible unitarizable representations are generic
  (`Classification.squareIntegrableGenericity`), as the Library's final-presentation lemma
  requires.
- `squareIntegrable_restricted_range_eq`: the range equality of step 2 (the hypothesis
  `SquareIntegrableSegmentRangeStatement`), restated as `A₂.range = A₃.range` with `A₂` typed with
  target `(w w')π'`, as in `HasSegmentDiagramInputs`, by `range_eq_of_natural` (module
  `PermutedDataTransport`).
- `squareIntegrable_fourth_exists_value_ne_zero`: `N(σ w, w'π', ·)` along `w'λ'` has a nonzero
  value at `s` under (a), (b), (c). The set where (a) and (c) hold is open
  (`isOpen_segmentConditions`). There `N(w', ·)`, `N(w, ·)`, `N(w w', ·)` and `N(σ w w', ·)` are
  holomorphic (`segment_restricted_holomorphic_ne_zero`, `segment_moved_restricted_holomorphic`),
  and the range of `N(w, ·)` lies in that of `N(w w', ·)` (step 2). Hence `N(σ w, ·)` is
  holomorphic there (`segmentDiagram_fourth_isHolomorphicAt`, with the reversal factorization
  `segment_reversal_factorization` and the presentations `segment_final_exists_presentation`,
  `segment_fourth_exists_presentation`). Its value is nonzero because `A₅ = A₄ A₁` and `A₅ ≠ 0`
  (`segmentDiagram_fourth_exists_value_ne_zero`).
- `hasSegmentDiagramInputs_squareIntegrable`: the inputs `HasSegmentDiagramInputs` at `s`, as in
  the Library's `hasSegmentDiagramInputs_segment`, with the range equality and the nonzero value
  from step 2 instead of `SquareIntegrableSegmentDiagramStatement`.
- `squareIntegrableSegmentDiagram_of_range`: `segmentDiagram_of_inputs` (module
  `GenericSegmentDiagramReduction`) applied to these inputs gives the conclusion of
  `SquareIntegrableSegmentDiagramStatement`.
