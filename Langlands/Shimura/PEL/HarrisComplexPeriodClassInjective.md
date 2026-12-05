# Injectivity of the period class map of numerical classes

- `exists_levelIso_of_dataPeriodClass_eq`: representatives with the same period
  class are related by a polarized rational isogeny transporting the level orbit
  of the first to the level orbit of the second. The isogeny comes from
  `exists_iso_of_classOf_eq` (`HarrisWeilPeriodIsogeny`). Both theorems take
  the full faithfulness of the complex torus functor
  (`ComplexTorusFullFaithfulnessStatement`, part of `ComplexRiemannStatement`)
  as a hypothesis.
- `numericalPeriodClass_injective`: the period class map of numerical classes
  is injective, by `HarrisNumericalWeilLevel.classOf_eq_iff`.

This is the injectivity part of the description of complex points of PEL
Shimura varieties in R. E. Kottwitz, *Points on Some Shimura Varieties Over
Finite Fields*, J. AMS 5 (1992), §8.
