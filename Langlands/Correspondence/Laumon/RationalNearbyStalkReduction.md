# Rational nearby stalks from finite-level continuity

`rationalNearbyStalkReduction` proves `RationalNearbyStalkReductionStatement`
by choosing an integral model `K₀` for `K`. The chart is noetherian by
`isNoetherian_of_endRing_chart`. Use `nearbyCyclesIntegralModel` for a diagram
with one vertex and no arrows. It gives the model over `𝒪_E`, derived
completeness, bounded constructibility, a lower cohomological bound and
an isomorphism from the rationalization to `K`. The integral reduction
proves that the nearby stalk of `K₀` is finitely generated.

For the reduction at exponent `m`, `boundedConstructible_derivedExtendScalars_integersModPowReduction`
gives a bounded constructible complex with finite discrete coefficients.
The characteristic of `k` is a unit in the coefficient ring by
`isUnit_ringChar_integersModPow`. The first clause of the finite-level
hypothesis therefore supplies continuity on its nearby stalk.

The model comparison is applied by
`isContinuousFiniteModelStalk_nearbyStalk_of_integralModel`. The two nearby
rationalization maps are invertible by `nearbyCyclesRationalization`.
The second input remains bounded below by the first scalar extension.
An invertible comparison onto the stalk of `K` is obtained by composing
with nearby cycles on the model isomorphism. The point has separably closed
residue field by `isSepClosed_strictResidueRing`, so
`coefficientChangeStalkSpans_of_isIso` with `Langlands.Sheaf.pointSectionsExtendScalars`
gives spanning of the rational stalk. Equivariance and the open integral
congruence classes from `RationalNearbyStalk` give the remaining inputs to
the finite-model criterion. The laws of the arithmetic Galois action come
from `rationalNearbyStalkGalois`.
