# Vanishing at a real factor without a unitary conjugate

`HasObstructedRealFactor` records an infinite place in the factorization set, a complex matrix chart carrying the twist to inverse adjunction, an associated pair with the local division test in that chart, and `ComplexPlaceTwistedData` at the component of the adelic point. The twisted norm in this chart has no unitary conjugate.

`HasVanishingRealFactor` records the chart, measure data and vanishing of the local twisted integral for every trace normalization. `HasObstructedRealFactor.vanishing` deduces this condition from association and the lack of a unitary conjugate.

## Origin and proof

The last clause of `ClozelRealPlace.IsAssociated` makes the orbital integral at this factor zero for the supplied trace-normalized centralizer measure and quotient. As in `HarrisClozelSignOrbitalProduct`, the chart splits off a matrix factor in the adelic group, intertwines the involutions and gives a two-factor product for the test. The theorem `twistedOrbitalIntegral_product_of_prescribedHaar` supplies a complementary measure for which the adelic integral is the product of the two orbital integrals. This gives `twistedOrbitalIntegral_eq_zero_of_vanishingRealFactor` and hence `twistedOrbitalIntegral_eq_zero_of_obstructedRealFactor`.

`divisionNormOneFibreOrbitalIntegral_eq_zero_of_vanishingRealFactor` uses closedness of the twisted orbit to obtain integrability. This allows the same comparison with the canonical average even for nonrational points.

For a rational norm-one point in a regular norm fibre, `divisionNormOneFibreOrbitalIntegral_eq_zero_of_obstructedRealFactor` uses closedness of the rational orbit for integrability, then the comparison `twistedOrbitalIntegral_eq_divisionCanonicalNormOne`. The nonzero factor from the positive centre cancels, giving vanishing of the orbital integral of the canonical average.
