# Orbital comparison after inserting a word

`kpRankTwoRegularWordOrbit` proves `KPRankTwoRegularWordOrbitStatement`.

First consider any pair of finite families satisfying `kpJointFiniteData`
and a full covering kernel with the prescribed factorization. Choose a lift
of the positive split scalar section. The first part of
`kpRankTwoRegularPowerOrbit` factors the normalized split averages. For a
root $x$ with regular power choose the star family supplied by
`kpArchRegularSplit`. Its representative gives the covering conjugates in
`jointPowerComparison_of_factored`, by `starOrbit_out` and the coordinate
identity of `kpTraceStarFamily`.

The split scalar formula gives equality of the two Weyl-weighted infinite
factors **before** integration over the joint orbit coordinates. Thus the
equality also holds after multiplication by a common scalar function of
these coordinates and integration. For the unweighted equality, use
`kpTraceFiniteMatch.to_place` at finite places and the joint comparison to
obtain one sufficiently large selection. `OrbitEvaluationData.eval` expands
both global integrals with the same constant, and all corresponding
factors agree. With a single infinite-place weight,
`JointOrbitComparison.infinite_difference` contains the difference of
the two weighted infinite factors, which vanishes. For a single finite
place, `JointOrbitComparison.finite_difference` yields the asserted
product directly.

Finally, `KPTraceCoverData.jointStandardWord.matching` with
`kpSphericalOrbitalTransfer` supplies the matching finite families for the
word. `kpLabelConvolutionWord` gives the required factorization of the
inserted kernel with $b$ unchanged. The two choices of coordinates on the
infinite adelic linear group agree entry by entry.
