# Normalized logarithmic translates of the spherical function

For \(X\) in the split Lie algebra, `normalizedSphericalLog` is
\[
v(X)=\rho(X)+\log\Xi(\exp(-X)).
\]
It is continuous, and \( |v(X+Y)-v(X)| \) is bounded by
\(|\rho(Y)|\) plus the Iwasawa log modulus of \(\exp(-Y)\). The bound
comes from additivity of \(\rho\), commutation in the split Lie algebra
and the right translation comparison for \(\log\Xi\).

For an inner-type group, suppose a finite joint eigenbasis of the nilpotent
Lie algebra has eigenvalues \(\alpha_i\) for the split adjoint action. If
all \(\alpha_i(X)\) tend to \(+\infty\) along a filter, the increments
\(v(X+Y)-v(X)\) tend to zero uniformly in \(Y\) on any compact set.

The proof uses the reflected compact averages with the Iwasawa increments
\(\psi_z(k)=-A(k\exp(-z))\) and their normalized weights \(w_z(k)\).
The logarithmic exponential average vanishes exactly for the exponent
\[
\rho(\psi_z(k))
  +\log\Xi(\exp(-X)k\exp(-z))
  -\log\Xi(\exp(-X)).
\]
The exponential of \(\rho(\psi_z(k))\) cancels the Iwasawa weight in
\(w_z(k)\), and the spherical product identity gives integral one.

The Iwasawa factorization expresses \(\exp(-X)k\exp(-z)\) as the product
of a contracting nilpotent factor, \(\exp(-(X+\psi_z(k)))\), and a
compact factor. Right compact invariance removes the last factor.
Uniform contraction for \(k\) in the compact group and the left
translation comparison bound the difference of the exact exponent and
\(v(X+\psi_z(k))-v(X)\) uniformly by a quantity tending to zero. The
logarithmic integral bound gives the required vanishing log-mean errors.
Adding a fixed shift to \(X\) preserves the divergence of each \(\alpha_i\),
so the errors also vanish at each shifted base point. The compact
averaging limit then gives the asserted uniform convergence.
