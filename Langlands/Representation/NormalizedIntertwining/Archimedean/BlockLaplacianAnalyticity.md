# Analyticity for the block Laplacian

`analyticOnNhd_unitsExtension_of_blockWords` proves real analyticity in the
invertible matrix chart for any smooth complex-valued function on
`GLₙ(F)` killed by a monic polynomial in the frame sum of squares. Here
`F` is an `RCLike` field and the real frame is `BlockUniformGrowth.frameDir`.

The proof transports matrix coordinates to a real Euclidean space by a
continuous linear equivalence. There the vector field for `X` is the linear
map induced by `g ↦ g X`. At an invertible `g`, left multiplication by `g`
carries the frame to a spanning family. The chain rule and
`rightDerivative_eq_fderiv` identify the Euclidean vector-field words with
the iterated right derivatives. The elliptic analyticity theorem
`Langlands.Analysis.analyticOnNhd_of_squareSum_polynomial` then applies.

`analyticOnNhd_unitsExtension_of_blockLaplacian` gives the same conclusion
for functions realized by a smooth derivative action on a complex vector
space. Expanding the polynomial by powers and each power by square words
gives the pointwise equation.
