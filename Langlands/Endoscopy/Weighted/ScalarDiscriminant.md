# Discriminant orders after extension of scalars

Let \(E\) be an identification of a scalar extension of Levi pairs over
\(F\subseteq K\), with ambient isomorphism \(G_K\simeq G'\). For
\(x\in\mathfrak g(F)\), `LeviExtension.discriminant` proves
\[
 D_{\mathfrak g'}(E_{\rm Lie}(x))
   = \iota_{K/F}\bigl(D_{\mathfrak g}(x)\bigr).
\]
Here the Lie discriminant is the determinant of the endomorphism
induced by \(\operatorname{ad}(x)\) on the quotient by its kernel.
When extension preserves the normalized orders on elements of \(F\),
`LeviExtension.discriminant_order` gives equality of the two
discriminant orders for any rational conjugate of \(E_{\rm Lie}(x)\).

The coordinate equivalence `LeviExtension.lieCoordinates` first
differentiates the inverse ambient isomorphism, then identifies
the Lie algebra of the pullback group with the Lie algebra of
the original group evaluated at \(K\). The bracket compatibility
of these maps makes the composite a Lie algebra equivalence.
On \(E_{\rm Lie}(x)\) the two changes of coordinates cancel, leaving
the extension of \(x\) on coefficients. Invariance of the discriminant
under Lie algebra equivalence and `GeometricLie.discriminant_extend`
give the displayed equality. Rational conjugation preserves the
discriminant by `LeviDescentActual.lieDiscriminant_smul_rational`,
so applying the order map proves the last assertion.
