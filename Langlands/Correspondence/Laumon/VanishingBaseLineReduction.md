# Twists of vanishing cycles by lines from the base: the reductions

The module `Langlands.Correspondence.Laumon.VanishingBaseLineReduction` proves the two
implications stated in `Langlands.Correspondence.Laumon.VanishingBaseLineReductionStatement`:

- `vanishingBaseLineTensorReduction : VanishingBaseLineTensorReductionStatement`, that is,
  `VanishingBaseLineSystemStatement` and `UnramifiedStrictLineStatement` imply
  `VanishingBaseLineTensorStatement`;
- `localFourierBaseLineTensorReduction : LocalFourierBaseLineTensorReductionStatement`, that is,
  the same two statements and `LocalFourierKernelBaseLineStatement` imply
  `LocalFourierBaseLineTensorStatement`.

## Proof

- `isCoefficientCompatible_withGeneric` and `isVanishingBaseLineSystem_withGeneric`: replacing
  the generic-fibre comparisons of a system of maps `S` by any other family `g`
  (`{ S with generic := g }`) preserves `IsCoefficientCompatible` and `IsVanishingBaseLineSystem`,
  which do not involve them (the proofs are by definitional unfolding).
- `exists_isSystem_baseLineSystem`: from `VanishingBaseLineSystemStatement`, every chart over the
  end trait of a finite field has a system `S` with `S.IsSystem` and a system of twists. Take the
  system and the twists given by the premise; choose for every `K` a morphism from the
  vanishing-cycles triangle to the triangle formed with the algebraic closure, over the identity
  and the generic-fibre comparison of nearby cycles (`exists_chartVanishingTriangle_hom_algebraic`,
  with the specialization clause of `nearbyGenericFibreComparison_spec`), and put its third
  component as the generic-fibre comparison. `VanishingCyclesMaps.isGenericCompatible_of`
  (module `VanishingCyclesTriangleReduction`) with `nearbyGenericFibreComparison_spec` gives the
  generic compatibility; the other three properties and the twists are unchanged.
- `vanishingBaseLineTensorReduction`: the system of `exists_isSystem_baseLineSystem` and
  `isChartUnramifiedTwist_of` (module `VanishingBaseLineUnramifiedTwist`) for the family
  `B ↦ B`, `B ↦ B ⊗ L|_X` with the identity isomorphisms.
- `localFourierBaseLineTensorReduction`: the same system on the chart `localFourierChart k`,
  bundled as a `LocalFourierSystem`; for each phase the natural isomorphism `κ` of
  `LocalFourierKernelBaseLineStatement` for the unramified line complex, and
  `isChartUnramifiedTwist_of` at the closed pair for the family of local kernels with the
  components of `κ`.

The proofs use only the axioms `propext`, `Classical.choice` and `Quot.sound`.
