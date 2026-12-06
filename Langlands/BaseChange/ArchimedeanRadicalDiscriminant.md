# The archimedean radical Jacobian and the relative discriminant

The radical change of variables in ordinary parabolic descent uses the
weight \(|D_{G/M}(m)|^{-1/2}\delta_P(m)^{1/2}\). The split-place comparison in
Henniart and Herb, *Automorphic Induction for GL(n) (over Local Nonarchimedean Fields)*,
§7.7 uses this descent. Here the coefficient field \(F\) is a
finite-dimensional normed extension of \(\mathbb R\), and \(|z|\) in the
weight means \(|N_{F/\mathbb R}(z)|\). On \(\mathbb R\) this is the usual
absolute value. On \(\mathbb C\) it is the squared complex norm.

The block coordinate map reindexes the rectangular entries \(X_{ij}\), \(i<j\),
by their positions in the full matrix. It conjugates the linear part of the
displacement to \(1-\operatorname{Ad}(m)^{-1}\) on the upper nilradical.
Restricting scalars from \(F\) to \(\mathbb R\) sends the determinant of an
\(F\)-linear operator to its field norm.

The determinant product and adjoint identities for the twisted relative
discriminant specialize to the identity field automorphism. Write \(a\) and
\(b\) for the absolute values of the real determinants of
\(1-\operatorname{Ad}(m)^{-1}\) on the lower and upper nilradicals. Write
\(c=|\det_{\mathbb R}(\operatorname{Ad}(m)|_{\bar{\mathfrak u}})|\) and
\(D=|N_{F/\mathbb R}(D_{G/M}(m))|\). The two identities give
\(D=ab=a^2c\). If the relative discriminant is nonzero, \(b=ac\) and
\(b^2=Dc\). Taking square roots gives the inverse determinant in
`ArchimedeanRadicalDiscriminantStatement`.

The positive function `archimedeanLeviHalfModulus` is \(\sqrt{c^{-1}}\).
The formula for the opposite-nilradical determinant expands \(c^{-1}\) as
the product of \(|\det m_i|^{n_j}/|\det m_j|^{n_i}\) over \(i<j\).
In particular, this function is continuous on the Levi.
`map_parabolicRadicalDisplacement_archimedean` substitutes the resulting
weight into the product Haar pushforward for the radical displacement.
