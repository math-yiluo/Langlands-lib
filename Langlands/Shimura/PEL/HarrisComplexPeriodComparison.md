# The period comparison of pointed Harris classes

- `periodClassEquiv U`: numerical classes at a Harris level `U` (over the
  complex point) correspond bijectively to pairs of a rational form class and a
  point of the level space `Sh` at the inverse-opposite level. It composes the
  bijective period class map (`numericalPeriodClass_injective`,
  `numericalPeriodClass_surjective`) with `periodLevelEquiv`, which classifies
  regular periods by the form index and the level space.
- `periodClassEquiv_map`: the comparison carries the transporter map of an
  arrow of levels to the identity on the form index times the level-space map
  of the inverse-opposite arrow.
- `cmHarrisPeriodClassEquiv V` is the comparison for the classes at the
  identity point of `Spec ℂ` at a small level, and
  `cmHarrisPeriodClassEquiv_map` its compatibility with transporter maps.
- `CMHarrisPeriodContinuity` is the proposition that the composite of the
  pointed class map of complex points with this comparison is continuous for the
  scheme point topology and the discrete form index.
- `cmHarrisPointedPeriodComparison`, given this continuity, is the
  `CMHarrisPointedPeriodComparison` with index the rational form classes
  (finite by the arithmetic of Harris forms, nonempty by the standard form).

The inputs `ComplexPolarizationRiemannStatement`, `HarrisRealHodgeComparisonStatement`,
`ComplexRiemannStatement` and `HarrisFormArithmeticStatement` and a complex
exponential system are hypotheses of the module. The comparison is the
uniformization `X_V(ℂ) ≅ ∐_{ker¹} Sh_V(ℂ)` of M. Harris and R. Taylor, *The
Geometry and Cohomology of Some Simple Shimura Varieties* (2001), §III.1,
printed p. 92, and R. E. Kottwitz, *Points on Some Shimura Varieties Over
Finite Fields*, J. AMS 5 (1992), §8.
