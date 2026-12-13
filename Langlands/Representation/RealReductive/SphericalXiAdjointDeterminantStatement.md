# Spherical decay for determinants involving the adjoint matrix

Let $R$ be a real reductive group, $d$ Iwasawa coordinates, and $a$ a basis
of the real Lie algebra with a finite index type. Write $M(g)$ for the
matrix of $\operatorname{Ad}(g)$ in this basis, regarded as a complex
matrix. For any compact set $S$ of complex matrices of this size,
`SphericalXiAdjointDeterminantStatement` gives $C>0$ and $b\in\mathbb N$
such that for all $g\in{}^0G$ and $U,V\in S$,
$$
 \sqrt{|\det(U+V M(g))|}\,\Xi_d(g)\le C(1+\ell_R(g))^b,
$$
where $\ell_R$ denotes Cartan length.

This extends the chamber estimate method of `SphericalXiDiscriminant` to
allow compact families of coefficients. Its motivation is to control the
volume expansion on selected subspaces in bounded frames. When the split
factor acts diagonally, each column of the determinant costs at most a
constant times the larger of one and the corresponding eigenvalue.
