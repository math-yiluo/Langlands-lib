# Comparing cocharacter tangents across a field embedding

Let $l$ and $K$ be extensions of a field $F$, with an $F$-embedding
$j:l\to K$ and $l$ infinite. Let $G$ be an affine group over $F$. Suppose
cocharacters $\chi$ of $G_l$ and $\psi$ of $G_K$ agree on all $t\in l^\times$
when their values are compared in $G(K)$ using $j$. Then
`CocharacterDescent.tangent_eq` identifies their Lie vectors in the geometric
coefficient space over $K$. The comparison uses the pullback equivalences for
the Lie kernels and the coefficient map induced by $j$.

This is an algebraic extension of the pointwise comparison in
`FacetCocharacterDescent`. `laurentValue` evaluates a cocharacter on the
universal Laurent variable and uses the affine base change equivalence to
regard the result as a point of $G$ over the Laurent polynomial algebra.
`extendLaurent` applies $j$ to the coefficients. Evaluation at a unit commutes
with this operation and a compatible map of test algebras, as can be checked
on individual Laurent monomials.

To prove `laurentValue_eq`, evaluate each global regular function on the two
Laurent points over $K$. Their specializations agree on $j(l^\times)$ by the
hypothesis. Multiplying the difference by a suitable power of the variable
yields an ordinary polynomial that vanishes on an infinite set. It is zero,
and cancellation of the invertible Laurent monomial gives equality of the
original Laurent polynomials. Affineness then gives equality of points.

Finally, specialize to the unit $1+\varepsilon$ over the dual numbers. The
coefficient map induced by $j$ preserves this unit, so the specialization
identity gives the tangent comparison in the identity kernels.
