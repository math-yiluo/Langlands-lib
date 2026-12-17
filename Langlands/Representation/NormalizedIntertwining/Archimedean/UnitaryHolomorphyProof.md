# Archimedean holomorphy of normalized operators for unitary blocks: the proof

The module `Langlands.Representation.NormalizedIntertwining.Archimedean.UnitaryHolomorphyProof`
proves `UnitaryHolomorphyStatement`: Mœglin–Waldspurger 1989, Proposition I.10
(p. 639–640), for `GL_N(ℝ)` and `GL_N(ℂ)`. It combines three Library results:

- the reduction `unitaryHolomorphyStatement_of_spehBlock_refinement`
  (module `...Archimedean.UnitaryHolomorphyReduction`), which derives
  `UnitaryHolomorphyStatement` from `SpehBlockHolomorphyStatement` and
  `RefinementHolomorphyStatement`;
- the theorem `spehBlockHolomorphy : SpehBlockHolomorphyStatement`
  (module `...Archimedean.SpehBlockHolomorphyProof`): holomorphy and nonvanishing of the
  normalized operators for families of Speh-type segment quotients of discrete series;
- the theorem `refinementHolomorphy : RefinementHolomorphyStatement`
  (module `...Archimedean.RefinementHolomorphyProof`): holomorphy of the normalized operators
  for a family of product presentations follows from holomorphy for the flattened family of
  pieces.

## Theorems

- `unitaryHolomorphyStatement_of_spehBlock` states that `SpehBlockHolomorphyStatement`
  implies `UnitaryHolomorphyStatement`. Its proof applies the reduction to its hypothesis and
  to `refinementHolomorphy`.
- `unitaryHolomorphy : UnitaryHolomorphyStatement` applies
  `unitaryHolomorphyStatement_of_spehBlock` to `spehBlockHolomorphy`.
