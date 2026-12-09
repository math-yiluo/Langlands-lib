# A polynomial numerator for the Weyl discriminant

The Weyl discriminant is the first coefficient of
\(\det((t+1)I-\operatorname{Ad}(g))\) that is nonzero somewhere on the
identity component. This is the discriminant used by Wallach, *Real Reductive
Groups I* (1988), §2.4.4, printed p. 63.

Let \(L_x\) denote left multiplication by \(x\) on the real algebra \(A\).
In a real basis of \(A\), the entries of \(L_x\) are linear in \(x\).
Its determinant \(d(x)\) is a polynomial function and is nonzero for units.
Applying the adjugate of \(L_x\) to \(1\) gives a vector with polynomial
coordinates which equals \(d(x)x^{-1}\) for units.

Choose a linear projection from \(A\) onto the Lie algebra \(\mathfrak g\).
Projecting \(Y \mapsto xY(d(x)x^{-1})\), with the inverse numerator expressed
by the adjugate, gives a matrix of polynomial functions. At \(x=g\) this
matrix represents \(d(g)\operatorname{Ad}(g)\). The determinant of the
corresponding shifted characteristic matrix supplies a polynomial numerator
for every coefficient, with denominator \(d(g)^{\dim_{\mathbb R}\mathfrak g}\).

The regular set is the nonvanishing set of the numerator for the Weyl
discriminant, so it is open. For connected real points, the polynomial density
of the identity component extends to each component by composing with a
linear left multiplication. Thus the numerator is nonzero somewhere on
every component.
