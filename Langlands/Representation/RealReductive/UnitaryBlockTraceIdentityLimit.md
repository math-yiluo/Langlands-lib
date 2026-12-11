# The trace-normalized unitary block identity limit

`unitaryBlockFourierJet` evaluates the weighted orbital jet on a cutoff
plane wave in Euclidean Fourier coordinates, using the product of
trace-normalized Haar measures.

`unitaryBlockTraceOrbital_identityLimit` gives uniform bounds near zero for
each angular derivative of the weighted block Lie orbital integral. It also
identifies the full collision limit as the product of the singleton trace
coefficients times the value of the test at zero. The test is smooth and
compactly supported in the ambient block matrix space, and the angle filter
approaches zero through all regular block angles.

Choose a product cutoff equal to one on the support of the test and at zero.
Transport the cutoff and test to a real Euclidean space by a continuous
linear equivalence. At each regular angle, `unitaryBlockOrbitalJet` is a
continuous linear functional on compact tests. The Fourier inversion formula
of `CompactTestFourierInversion` evaluates this functional by integrating
its localized wave evaluations against the Schwartz Fourier transform of
the test. Thus the representation applies to the angular derivative
evaluated on any tuple of directions.

The polynomial frequency bound in `UnitaryBlockPlaneWaveBounds` gives an
integrable majorant after multiplication by the Schwartz Fourier transform.
For each fixed derivative order, the resulting estimate includes the
product of the norms of the directions, so it bounds the multilinear
operator norm. For the root directions of the full collision operator, the
pointwise limit in `UnitaryBlockPlaneWaveLimit` gives the limit under the
Fourier integral by dominated convergence. Fourier inversion at zero supplies
the value of the original test at zero.
