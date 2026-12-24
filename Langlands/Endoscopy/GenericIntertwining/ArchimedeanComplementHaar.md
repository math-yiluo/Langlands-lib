# Invariant quotient measures and Haar uniqueness

For a Weyl lift admitting opposite representatives, `invertedSection`
is the inverse of `complementHomeomorph` followed by inversion in the
complementary subgroup. If \(s\) denotes this map, then
\(s(xu^{-1})=u s(x)\) for \(u\) in the complement. Consequently the
pushforward of a right invariant quotient measure is left invariant.

`haar_invertedSection` applies this calculation to a nonzero Borel measure
finite on compact sets. Transport by the homeomorphism preserves both
properties. On the second countable locally compact subgroup, regularity
and left invariance then give positivity on nonempty open sets. Thus the
transported measure is a left Haar measure.

`measure_eq_smul` applies Mathlib's uniqueness theorem
`Measure.isMulLeftInvariant_eq_smul` to two such pushforwards. The Haar
scalar factor is positive. Injectivity of pushforward along the measurable
embedding gives the same proportionality on the quotient. Choosing a
specific normalization requires fixing this scalar separately.
