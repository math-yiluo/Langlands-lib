# A spherical majorant for real standard matrix coefficients

For any compact-finite standard vector and inverse principal series test on the same real general linear group, `realStandardSphericalCoefficient` bounds the absolute value of their matrix coefficient at `g` by a constant times the compact integral of `‖expFun (-t) (κ g)‖`. Here `t` repeats the real inducing exponent of each block at its positions. The constant is independent of `g`.

The proof inserts the torus rotation average in the matrix coefficient integral. Fubini and left invariance of Haar measure on the orthogonal group identify the inserted average with the coefficient times the positive mass of the torus measure. The pointwise bound on the averaged integrand is `RealInducedStandardBound.exists_bound`. Its second comparison function is evaluated on the orthogonal group, where it is one. Integrating the remaining absolute value and using Haar invariance again gives the spherical majorant.
