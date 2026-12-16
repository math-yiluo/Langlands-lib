# Conjugacy after forgetting the marking

In `EllipticPlanes`, a `SignedOrder m` is a permutation \(p\) of the first
\(m\) pairs and one bit per pair. It matches the complex tuples \(a,b\) when
\(a_i=b_{p(i)}\) for an unset bit and \(a_i=b_{p(i)}^{-1}\) for a set bit.
There is no equation on the last scalars. On the signs of the definite real
planes the pullback sends \(t\) to \((t_{p(i)})_i\) with the final sign unchanged.
The bits only reverse orientations, so they play no role in this pullback.

`RealEllipticOrbitStatement` states the following comparisons for two signed
charts of the same real form with signs \(s,t\) and compatible complex charts
\(E,F\).

* A matching order gives conjugacy of `E.twisted a` and `F.twisted b` by the
  complex special orthogonal group. This implication allows repeated spectrum.
* Suppose \(u,v\) are tuples of circle elements and \(δ,γ\) are real isometries
  realizing the respective twists. If the spectrum of the first twist is simple,
  then \(δ,γ\) are conjugate by the real special orthogonal group exactly when
  an order matches the two circle tuples and pulls \(t\) back to \(s\).

The module proves the necessary spectral comparison over the complex numbers.
Under an intertwiner, an eigenvector supported on a single axis has a nonzero
image. A nonzero coordinate of this image detects the same eigenvalue. With
simple source spectrum, the first \(m\) eigenvalues avoid \(1,-1\), and no two
can come from the same target pair, even with opposite orientations. This gives
a permutation by finiteness. A matching order transports simplicity to the target,
so it is unique. The module also proves that an orthogonal conjugator for an
element of determinant \(-1\) can be taken special by multiplying it by that
element if necessary.

Assuming the statement, the module concludes that for simple source spectrum,
complex conjugacy is equivalent to existence of a unique matching order, or
equivalently to inclusion of the source spectrum in the target spectrum. For
real realizations and such an order the signs give the remaining test. With
`RealEllipticRegularStatement` this applies to an abelian special centralizer.

This comparison is derived from the signed plane model for the orthogonal case
of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, arXiv:2410.13504v3, Appendix E.1.
The motivation is the passage to the norm and the fixed Weyl orbit in
Kaletha–Mezo, arXiv:2605.06922v1, §6.9, pp. 71–72. Interchanging the isotropic
axes inverts a multiplier, and the last reflected plane has eigenvalues \(1,-1\)
for every scalar. Over the reals a conjugator has to preserve the definite
signs on the matched planes. The comparison concerns elements already given
in these charts and makes no claim that all elliptic elements admit them.
