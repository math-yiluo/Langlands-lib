# The archimedean segment diagram of normalized operators

`segmentDiagram : SegmentDiagramStatement` proves the Proposition of Mœglin and
Waldspurger, *Le spectre résiduel de GL(n)*, Annales scientifiques de l'École Normale
Supérieure 22 (1989), §I.11, printed pp. 640–643, for `GL_N(ℝ)` and `GL_N(ℂ)`, in the
form stated in `Langlands.Representation.NormalizedIntertwining.Archimedean.SegmentDiagram`.

The module contains no new mathematical argument. It applies two reductions to theorems
proved elsewhere in the Library.

- `segmentDiagramAtPoint_of_inputs : SegmentDiagramAtPointStatement` gives §I.11 (ii) at
  the point `s`: the equality of images and the holomorphy assertions at `s`. It applies
  `segmentDiagramAtPointReduction` to
  - `Archimedean.unitaryHolomorphy` (MW Proposition I.10, `UnitaryHolomorphyStatement`),
  - `restrictedCocycle` (the cocycle relation §I.1 (1) along a parameter map,
    `RestrictedCocycleStatement`),
  - `segmentRealization` (the realization of `I(J, t)` as an image,
    `SegmentRealizationStatement`),
  - `segmentImageAtPoint` (the inclusion of images at `s`, `SegmentImageAtPointStatement`),
  - `segmentQuotientHolomorphy` (the holomorphy at `s` obtained from that inclusion,
    `SegmentQuotientHolomorphyStatement`).
- `segmentDiagram` applies `segmentDiagramReduction` to `Archimedean.unitaryHolomorphy`,
  `restrictedCocycle`, `segmentRealization`, `segmentQuotientFactorization` (the
  factorization of `N(σw, w'π', w'λ'(t))` through the image of the realization,
  `SegmentQuotientFactorizationStatement`) and `segmentDiagramAtPoint_of_inputs`.

The order of the arguments is that of `SegmentDiagramAtPointReductionStatement` and
`SegmentDiagramReductionStatement`. The name `Archimedean.unitaryHolomorphy` is written
qualified to distinguish it from the non-archimedean `unitaryHolomorphy` in the namespace
`Langlands.NormalizedIntertwining`.
