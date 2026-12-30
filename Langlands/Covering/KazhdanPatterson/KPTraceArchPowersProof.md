# Matched archimedean convolution powers

`kpTraceArchPowers` proves `KPTraceArchPowersStatement` by applying `kpTraceArchPowers_of_blockStep` to `realSpinBlockStep` for every positive first block size and every integral cocycle parameter.

The reduction assembles the totally complex and degree one cases with the real double cover case. The real orbital comparison uses rank two matching and induction on nonreal spectral roots. A real matrix with the selected complex conjugate pair is conjugate to a block matrix with a final two-dimensional complex scalar block. Replacing the pair by suitable positive split eigenvalues reduces the number of nonreal roots. The block step recovers matching for the original matrix with the required root sign by parabolic descent, the rank two Abel identity and elliptic square transfer.

The reduction retains the given compatible central characters, their local restrictions and the chosen central Haar measures. Its conclusion supplies the measures and test families in `MatchedPowers` for the spherical cuspidal index. No trace comparison or correspondence theorem is used in this deduction.
