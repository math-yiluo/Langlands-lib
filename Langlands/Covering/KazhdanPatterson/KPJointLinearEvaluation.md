# Evaluating ordinary orbits even when powers are singular

`LinearOrbitFactors` records the ordinary side of the factorization in
`KPRankTwoJointPowerOrbit`. It requires a regular semisimple element, the
inclusion of its Weyl support in the selected finite set and a product
formula for the function on its orbit. The power of the element may be
singular.

`eventually_linearOrbitFactors` proves these conditions for every
sufficiently large selection of finite places for `kpJointLinearTest`
under `kpJointFiniteData`. Enlarge the set to include the exceptions to
unit normalization, the determinant support of the representative and
the Weyl support. The determinant condition holds on every conjugate.
The norm-one representative is the conjugate itself and `tail_finite`
extracts the common tail indicator.

For any `OrbitEvaluationData`, vanishing of the infinite orbital integral
then forces the ordinary integral and all integrals weighted at a selected
finite place to vanish. The analogous statement for a weight at infinity
requires vanishing of the corresponding weighted infinite integral. These
are applications of `JointOrbitEvaluation` and its single-place formulas
`mul_finite` and `mul_infinite`.
