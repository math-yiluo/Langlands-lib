# Scaling the elliptic star sign

This module derives the scalar transformation of the sign in
[MetaplecticStarMap](MetaplecticStarMap.md) for positive rank in characteristic
zero on the elliptic locus where $R(g)\ne0$. Given a root of an irreducible
characteristic polynomial in a field of degree $r$, evaluation identifies its
adjoined-root field with the supplied field. The conic criterion transfers the
quadratic Hilbert symbol along this isomorphism.

For $ag$ the two symbol entries become $ax$ and $a^{r-1}y$ in the same field.
By [the norm formulas](KPEllipticStarNorm.md), the mixed term involving $y$
is trivial, while the other is $(a,\det g)_F^{r-1}$. The term involving two
scalars disappears because $r(r-1)$ is even. Scaling the skew derivation
multiplies its determinant by $a$ to the number of increasing pairs. Symmetry
and $(a,-1)_F=(a,a)_F$ give the remaining factor in `sign_scalar`.
