# Vanishing of sign-invariant division fibre weights

Let `D` be a Harris division datum and let `δ` be an algebra unit with regular
twisted norm. `HasRealSignInvariantFibreIntegrals` says that at some real place
of the regular norm fixed field, multiplication by the fibre's real sign unit
preserves each twisted orbital integral for the given quotient measure and test.
`hasRealSignInvariantFibreIntegrals_of_algebraChart` proves this property for a
factored canonical norm-one test with `HasAlgebraChartTwistedData` and compatible
fibre measures. The proof checks the real local orbital integral at principal
points using regularity in the algebra chart, then uses
`divisionNormOneFibreOrbitalIntegral_signUnit_mul_of_rational` to extend to
the whole fibre.

`divisionNormOneFibreClassWeight_eq_zero_of_no_contributingPrincipal` assumes
this invariance and that the test vanishes on the twisted conjugates of every
principal point in the fibre. A principal norm class is represented by such a
point, so its orbital weight is zero. At a real place of the fixed field, the
quadratic centralizer field is complex. Real sign translation carries every
class without a principal representative to a principal class and preserves
its weight. This gives vanishing at every class, and
`divisionFibreTotalWeight_eq_zero_of_no_contributingPrincipal` takes their sum.

## Origin

Clozel (1991), §4.3, (4.11)–(4.14), pp. 124–125, uses real twisted
Euler–Poincaré orbital integrals to remove the unstable part of the sum over a
regular norm fibre. Here the vanishing criterion follows by applying the
resulting real sign symmetry directly to the quadratic idèle norm classes of
the fibre.
