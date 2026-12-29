# Proof of the upper cutoff formula

Fix a compact lift \(f\) of \(u\) and form the product test
\[
 K(x,z)=b(H(x)) f(i_g(z)x).
\]
Both factors are locally constant. On the nonzero set of the product,
the linear height of \(i_g(z)\) is a difference of a height in the
support of \(f\) and a height in the support of \(b\). Each of these
sets is finite. The fibres in the center are empty or translates of
the compact kernel. Consequently \(z\) belongs to a compact set and
\(x=i_g(z)^{-1}y\) with \(y\) in the compact support of \(f\). This
proves compact support on the product.

Integration against \(\chi(z)\,dz\) defines a distribution because
the character is continuous and tests have compact support. Applying
this distribution in the second variable gives a compact test with
values \(b(H(x))u(x)\) by the projection formula. For the compact
point distribution in the first variable, `Distribution.tensor_fubini`
permits the opposite order of evaluation. Each slice in \(x\) is the
height cut of the translate by \(z^{-1}\). The multiplier law brings
out \(b(H(j_g(p)))\), and `CentralTower.covariance` replaces translation
of the test by translation of the point by \(i(z)\). The remaining
integral is `CentralTower.Laws.average`. This proves
`twistedCentralSlice` for every point with the same compact test.
