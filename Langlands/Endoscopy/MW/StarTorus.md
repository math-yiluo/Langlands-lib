# Simultaneous normal coordinates for a matrix torus

`StarTorusStatement` is an internal linear algebra result for choosing
matrix coordinates in the Levi construction. Let $H$ be an algebraic
subgroup of $\mathrm{GL}_n(\mathbb C)$ stable under conjugate transpose,
and $T$ a matrix torus in $H$. There exists a single $a\in H$ such that
for every $t\in T$ the matrix $a^{-1}ta$ is normal, and whenever an
invertible matrix $g$ commutes with this matrix, so does $g^*$.

The motivation is the condition `MatrixLGroup.IsReductiveModel` used
in `DualProductStatement`. Its stability condition for a standard Levi
requires closure under conjugate transpose of the centralizer of a
cocharacter. This result allows the same coordinates for all
cocharacters taking values in the given torus. Since the change of
coordinates is internal to $H$, it preserves the ambient subgroup.

The result combines internal conjugation of compact subgroups to
unitary groups (`PolynomialStarCompactConjugacy.exists_conj_unitary`)
with the fact that restriction to the product of circles distinguishes
the integral torus characters. The last assertion is the matrix case
of Fuglede's commutation theorem.
