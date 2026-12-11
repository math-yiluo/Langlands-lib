# Uniform bounds for regular block orbital jets

`unitaryBlockSingletonAngleProjection` selects one eigenvalue block in
singleton torus coordinates as a continuous real linear map.

Fix a compactly supported smooth cutoff in each eigenvalue block. In the
region where each singleton angle is regular and has norm at most one,
`exists_uniform_unitaryBlockProductPlaneWave_jet_bound` bounds the norm of
the order-\(j\) derivative of the weighted block orbital integral on the
localized wave by \(C(1+\|\xi\|)^m\). The constants depend on the cutoffs
and \(j\), with uniformity in the covector and angles.

The estimate comes from the singleton orbital seminorm bound in
`UnitaryLieUniformTestSeminorm` and the test derivative estimate in
`CompactTestFourierInversion`. Covector restriction costs the norm of
the block inclusion, and composition with the angle projection costs
its operator norm to the derivative order. The factorization in
`UnitaryBlockOrbitalProducts` and `UnitaryBlockPlaneWaves` reduces the
remaining calculation to the higher product rule. Each term in that rule
uses a derivative through order \(j\) in each block. Taking the product of
the singleton bounds adds the polynomial exponents.
