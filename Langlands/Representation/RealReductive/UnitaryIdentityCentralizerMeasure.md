# Measures on the centralizer of the unitary identity

The point at zero torus angles is the group identity. Its centralizer is the
whole group and its Lie centralizer is the whole unitary Lie algebra.
`unitaryIdentityCentralizerEquiv` realizes the first identification by the
subgroup inclusion as a multiplicative homeomorphism.

Write \(\mu\) for the ambient Haar measure, \(\eta\) for the pushforward of
the identity centralizer measure along this equivalence, and \(\nu\) for the
compatible quotient measure. `OrbitMeasures.hasTraceDensity_map_identityCentralizer`
gives \(\eta\) the trace density of the centralizer at the same scale. The
matrix map after inclusion is the centralizer matrix map, so the measures of
the preimages of the exponential boxes in the density definition agree.

`OrbitMeasures.measure_eq_smul_map_identityCentralizer` proves
\(\mu=\nu(Z\backslash G)\eta\), where \(Z\) is the identity centralizer.
The quotient consists of one point, and the subgroup average of a continuous
compactly supported test is its integral against \(\eta\) by right invariance.
The Weil formula then gives equality of the integrals of these tests and hence
equality of the regular measures.
