# Rational vanishing stalks for a compatible system

`rationalVanishingStalkReduction` proves `RationalVanishingStalkReductionStatement`
for the supplied system `S`. It chooses a derived complete bounded
constructible model `K₀` of `K` over `𝒪_E` by the one-vertex case of
`nearbyCyclesIntegralModel`. The proof uses functoriality, the Galois
action and coefficient compatibility from `S.IsSystem`, along with the
finiteness and continuity hypotheses on the finite stalks of `S`.

`moduleFinite_vanishingStalkCohomology_of_finite` applies
`derivedCompleteSectionsFinite` to the direct image to `Spec ℤ` of
the vanishing stalk of a derived complete input. Its reductions identify
with the direct images of the stalks of the reduced input. This uses
`pointSectionsReductionIso` followed by the stalk pullback and the direct
image of the isomorphism `S.isIso_arithmeticCoefficientMap`. The finite
cohomology assumption for all positive reductions then gives finite
generation over `Γ 𝒪̲_E`. At the integral model of `K`, that assumption
comes from the finite vanishing stalk hypothesis on `S` and bounded
constructibility of the reductions.

`isContinuousFiniteModelStalk_vanishingStalk_of_integralModel` uses the
two arithmetic coefficient comparisons of `S` and the map induced by
the model isomorphism. The comparisons are invertible by the nearby
rationalization result and `S.IsCoefficientCompatible`. Their equivariance
uses the action compatibility clause and equivariance for the map induced
by the model isomorphism. At the separably closed point the map from
integral stalk cohomology to rational stalk cohomology has spanning image
by `coefficientChangeStalkSpans_of_isIso`.

At each reduction the finite vanishing stalk hypothesis supplies continuous
orbit maps, since the reductions are bounded constructible and the
characteristic of `k` is a unit in the coefficient ring. The comparisons
are invertible and equivariant by `nearbyCyclesReduction` and coefficient
compatibility of `S`. Hence `isOpen_pointStalk_congruence_of_isIso_reduction`
gives the open congruence classes on the integral stalk. The rational
action laws are `rationalVanishingStalkGalois`. The model criterion combines
these results to give `IsContinuousFiniteModelStalk` with the original
`rationalPointStalkAction` and `S.act`.
