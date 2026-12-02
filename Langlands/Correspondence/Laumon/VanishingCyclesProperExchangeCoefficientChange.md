# Changes of coefficients of proper exchanges

`HasProperExchangeCoefficientChange` expresses the existence of a proper exchange of
vanishing-cycles triangles after a change of coefficients. Its third component corresponds to
that of the original exchange. `HasProperExchangeCoefficientChange₂` expresses two successive
changes with this compatibility at each step and componentwise invertibility at the last ring.
These are the conclusions of the corresponding theorems in
`VanishingCyclesProperExchangeConsequences`.

For a coefficient map `α`, `hasProperExchangeCoefficientChange_of_isIso_app` deduces the
nearby-cycles comparison from the direct-image comparison for the target chart’s generic
inclusion, using `isIso_chartNearbyCyclesCoefficientMap_of_isIso`. Together with the
comparison for the direct image along the chart morphism, this supplies the inputs to
`exists_vanishingTriangle_properExchange_coefficientChange`. The variant
`hasProperExchangeCoefficientChange_of_isIso` takes the two comparisons as invertible natural
transformations and applies their component isomorphisms.

The same factorization of the nearby-cycles comparison for both coefficient maps supplies the
inputs to `exists_vanishingTriangle_properExchange_coefficientChange₂`. The criterion
`hasProperExchangeCoefficientChange₂_of_isIso_app` also takes invertibility of the first and
second components of the exchange with the final coefficients. The proof identifies instance
proofs by proof irrelevance when it applies those consequences.

`isGE_genericPullPush` transports a lower cohomological bound through derived direct image of
the strict chart morphism and derived pullback to the target chart’s geometric generic fibre.
It composes `Functor.isGE_rightDerivedFunctor_obj` with `isGE_leftDerivedUpperStar_obj`.
