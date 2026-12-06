# Diagonal exponents of upper triangular similitudes

`upperTriangularPoints` is the subgroup of points with upper triangular
matrices at every label. Diagonal entries multiply within this
subgroup and invert under inversion. For an upper triangular point
with multiplier \(\mu\), the similitude equation gives
\[
  b_{i,jj}\,b_{\bar i,j^{\mathrm{rev}}j^{\mathrm{rev}}}=e(\mu),
\]
where \(\bar i\) is the conjugate label and \(j^{\mathrm{rev}}\) is
the reversed index.

`isIwasawaExponent_unique` compares two representatives \(x=t u\)
and \(y=t' u'\) of the same left coset modulo the integral level. The
diagonal of \(x^{-1}y\) has entries \(p^{d'-d}\), where \(d\) and \(d'\)
are the corresponding labelled exponents. Both \(x^{-1}y\) and its
inverse are integral, so \(d'-d\) and \(d-d'\) are nonnegative. The
exponents on the CM section determine the coordinate array of the
cocharacter. A reversed entry on the conjugate section then
determines its multiplier exponent, using positive rank.

For existence, `exists_isIwasawaExponent_of_upperTriangular` starts
with an upper triangular point \(b\) for which the norms of the
diagonal entries and multiplier are integral powers of
\(\lVert p\rVert\). If the corresponding exponents are \(d_{i,j}\)
and \(m\), the diagonal similitude identity gives
\(d_{\bar i,j^{\mathrm{rev}}}=m-d_{i,j}\). The diagonal exponents
are invariant under the label permutations of the automorphisms
fixing the coefficients, by equivariance of \(b\) and invariance of
the norm.

Descent gives two diagonal points. The point \(t\) has entries
\(p^{d_{i,j}}\) and multiplier \(p^m\), and realizes the cocharacter
obtained by restricting \(d\) to the CM section. The point \(s\) has
the diagonal and multiplier of \(b\). The diagonal entries of
\(k=t^{-1}s\) have norm one, so \(k\) and \(k^{-1}\) are integral.
The point \(u=t^{-1}bk^{-1}\) is upper triangular with diagonal
entries and multiplier equal to one. The identity \(b=tuk\)
gives the required representative of the left coset of \(b\).
