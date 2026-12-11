# Product cutoffs and plane waves in unitary block coordinates

The block matrix equivalence in `UnitaryBlockSingletonCoordinates` identifies
the ambient space with the finite product of singleton matrix spaces.
`unitaryBlockProductCompact` and `unitaryBlockProductCutoff` transport products
of compact supports and smooth cutoffs along this equivalence. Given a compact
set of block matrices, each of its coordinate projections, with zero adjoined,
fits inside a closed ball. Smooth bumps on these balls give the individual
cutoffs in `exists_unitaryBlockProductCutoff`.

The plane-wave factorization follows from linearity of the real covector and
the identity \(\exp(z+w)=\exp(z)\exp(w)\). The sum of the singleton inclusions
of the block coordinates recovers the original matrix tuple, so the covector
is the sum of its restrictions to those inclusions.
`fixedSupportPlaneWaveTest_unitaryBlockProductCutoff` therefore writes the
localized wave as a product of localized waves. Each restricted covector has
norm bounded by the norm of the original covector times the operator norm of
the corresponding inclusion.
