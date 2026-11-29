# The full-parabolic pairing in norm-one coordinates

Module `Langlands.Global.AdelicTopPairingTransport`.
`StandardParabolicFamily.topPairingTransport` proves `TopPairingTransportStatement`.
Suppose the norm-one quotient pairing of two smooth rational functions is integrable.
At a fixed central shift where the first function is invariant and the second transforms
by \(s\), the compact-times-Levi pairing for the full standard parabolic is integrable.
Its integral is the norm-one integral times \(\overline{s}\) and a positive Haar factor.

The full Levi is isomorphic to the ambient group. The induced norm-one quotient map
transports the chosen Haar measure to a positive multiple of the ambient measure.
The compact subgroup is contained in the norm-one group, so each right translation by
a compact point preserves the ambient quotient Haar measure. The two facts give a
measure-preserving map on the product, followed by projection to the second factor.
The first factor has mass one. Consequently the resulting map to the ambient norm-one
quotient transports the product measure to the same scaled Haar measure.

The two covariance laws identify the original product integrand with the pulled-back
norm-one integrand times \(\overline{s}\). This uses the point formula for
`normOnePairingSlice` on the quotient representative and the actual full Levi
isomorphism. The measure relation proves integrability and the equality of integrals.

The formula compares the full-parabolic specialization of the pairing in Delorme,
*On the spectral theorem of Langlands* (2023), §3, (3.7), with the norm-one integral
in (4.6).
