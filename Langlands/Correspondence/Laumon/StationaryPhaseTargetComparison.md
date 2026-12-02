# The strict target comparison at infinity

Laumon, *Transformation de Fourier, constantes d'équations fonctionnelles et
conjecture de Weil* (1987), Proposition (2.3.3.1), printed p. 161, passes from
nearby cycles on the target trait to nearby cycles of the extended kernel by
proper base change. The map `infiniteFourierTargetComparison` in
`StationaryPhase` is the comparison of the two complexes on the strict target
before applying nearby cycles.

`isIso_infiniteFourierTargetComparison` proves that this comparison is
invertible if `infiniteFourierTraitRestrictionMap` is invertible at the input
complex. The Lean proof checks the seven factors of the published map. They
are two pullback composition comparisons, the pullback of trait restriction,
the pullbacks of an equality transport and a direct-image composition
comparison, the counit for the structure map of the strict identity chart,
and the direct image of a pullback composition comparison. The identity
chart's structure map is an isomorphism, hence an open immersion. The
counit is invertible by full faithfulness of derived direct image for an
open immersion.

`InfiniteFourierTargetComparisonReductionStatement` specializes this
argument to the infinity comparison supplied by
`ArithmeticFourierTraitRestrictionStatement` for every bounded constructible
input. `infiniteFourierTargetComparisonReduction` proves the implication by
extracting the invertibility clause for trait restriction at infinity. It
applies to any additive character in the arithmetic Fourier setting.
