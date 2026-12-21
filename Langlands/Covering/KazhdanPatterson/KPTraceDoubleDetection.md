# Detecting the spherical source in degree two

`KPArchRadial.exists_doubleLinearPowers` chooses local radii and a positive
scale for which `doubleLinearKernel` satisfies `KPTraceLinearPowers` on any
linear cuspidal source spherical at infinity. Real and complex coordinates
may both occur. The real and complex matrix groups carry arbitrary Haar
measures.

The common degree-two height `doubleHeight` is computed after embedding the
completion into the complex numbers. `doubleLinearPower_initial` uses the
real and complex radial formulas to show that the first factor is real and
nonnegative, and strictly positive exactly below the chosen height bound.
The height is continuous and can be at most twice the rank only on the
local maximal compact. Fix a preliminary bound larger than twice the rank.
Outside a given open neighborhood of the compact, minimize the height on
the closed support of this preliminary test if that part of the support is
nonempty. Lowering the bound to at most this minimum gives a test supported
in the neighborhood and positive at the identity.

`doubleLinearTensor` takes the product in infinite coordinates. Its scaled
power law follows by `exists_scaled_tensor`, which accounts for the choice
of Haar measure on the adelic group. This law gives compact support at every
index, and the local smoothness results give a smooth product. These are the
kernels `doubleLinearKernel`.

A nonzero fixed vector supplies an open neighborhood of the standard maximal
compact where its matrix coefficient has positive real part, as in
`exists_positive_detection_nhds`. Choose local neighborhoods whose product
lies there, then choose the radii as above. The product at index zero remains
nonnegative and positive at the identity, so its integrated operator is nonzero.
