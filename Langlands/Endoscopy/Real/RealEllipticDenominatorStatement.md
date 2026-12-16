# The twisted denominator in signed elliptic coordinates

Let \(A(a)\) be rotation by \(a\in(\mathbb C^\times)^{m+1}\) composed with the
exchange of the last two isotropic axes of a single plane. The other planes
are numbered \(0,\ldots,m-1\), and `none` labels the distinguished last plane.
The isomorphism `axes` changes from pairs of coordinates to the split space.
`cross_axes` identifies the forms and `action_chart` carries the twisted
operator in a complex chart to \(A(a)\).

Order the left axes by increasing plane number, with the distinguished
plane last, and follow them by the right axes in reverse order.
Let \(\mathfrak u\) be the complex space `lower` of strictly lower triangular
matrices skew for the split form. `RealEllipticDenominatorStatement` asks
that \(\operatorname{Ad}(A(a))\) preserve this space and that
\[
 \det(1-\operatorname{Ad}(A(a))|_{\mathfrak u})=
 D(a):=\prod_{0\le i<j<m}(1-a_j/a_i)(1-(a_i a_j)^{-1})
       \prod_{0\le i<m}(1-a_i^{-2}).
\]
The two factors for \(i<j<m\) correspond to the roots \(e_j-e_i\) and
\(-e_i-e_j\). The two root lines indexed by \(i\) and the distinguished
plane are exchanged, with product of multipliers \(a_i^{-2}\). Thus the
last coordinate drops out. For \(m=0\) the product is empty.

`product_ne_zero_iff` proves that \(D(a)\ne0\) exactly when the eigenvalues
\(a_i,a_i^{-1}\) for \(i<m\) and \(1,-1\) are pairwise distinct. The factors
exclude coincidence between ordinary planes and exclude \(a_i=\pm1\), which
also rules out coincidence within an ordinary plane. Assuming the determinant
identity and `RealEllipticRegularStatement`, `regular` equates nonvanishing
of the determinant with commutativity of the special orthogonal centralizer.

Under the determinant identity, `term_eq` computes a single quotient in the
character formula. For a regular compact point \(u\), a normalized pairing,
a frequency with sign label \(r\) and exponent vector \(b\) vanishing on the
last plane, and charts of signs \(s,t\), this quotient is
\[
 \frac{\big(\operatorname{signLabel}(w^*t/s,r)\,
                  \operatorname{ellipticCharacter}_b(w^*u)\big)^{-1}}{D(w^*u)}.
\]
Here \(w\) is a signed order, and \(w^*\) denotes the corresponding pullback.
The proof uses the pairing calculation for the inverse dual class. Changing
the lift by a rotation only changes the last multiplier in the denominator,
and signed reordering preserves simplicity of the spectrum.

This is a type D calculation for the even orthogonal setting of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin,
[Appendix E.1](https://arxiv.org/abs/2410.13504v3). The model follows
Kaletha–Mezo, [§§2.3, 2.5, 6.9–6.10](https://arxiv.org/abs/2605.06922v1),
especially (6.9.5) and the root orbit calculation leading to (6.10.3).
For the chamber of strictly descending positive ordinary exponents and
last exponent zero, \(d\tau=if\) gives \(R_f^+=R_\tau^-\), hence the lower
triangular choice. The determinant statement itself is independent of the
exponents. Identifying the pairing, the chamber and the common sign for a
given packet is a separate comparison.
