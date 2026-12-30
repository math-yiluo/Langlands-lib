# Integration after absolute convergence

For one test, `thetaConverges` excludes all the maximal standard
parabolics by applying `parabolicEigenvalue` to each contributing
rational vector. The subset obtained by omitting a simple root is
proper since that root belongs to the full set.

Use `parabolicCover` to obtain coordinates adapted to the simple
roots. The change of coordinates in `lieSchwartz` puts the test in
the Schwartz–Bruhat space in those coordinates. The chamber estimate
`chamberIntegrability` gives the uniform bound and the two
integrability assertions. Pointwise absolute summability at each
representative follows from `lieThetaDescent`.

For `integratedPoisson`, the Fourier assertion of `lieSchwartz`
allows the convergence argument to be applied also to the transformed
test, with its own support hypothesis. On each quotient class use
the inverse of the representative in `lieTheta` as the conjugator
in `adjointPoisson`. Its `HasSum` identity identifies the two complex
sums pointwise. Integrating the equality proves the claim without
exchanging a sum and an integral.
