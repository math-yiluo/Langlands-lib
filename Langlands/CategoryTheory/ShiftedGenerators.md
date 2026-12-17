# Homogeneous generators from an adjunction

Let $F:C\rightleftarrows D:G$ be an adjoint pair between preadditive
categories with additive integer shifts. Assume that $F$ is additive and
commutes with shifts, and fix $e:F(A)\simeq B$. Suppose given a finite
direct sum decomposition of $G(B)$ with inclusions $s_j:P_j\to G(B)$
and projections $p_j$. In Lean the three conditions on the composites
express the identity resolution, the retraction at each index and zero
composites across distinct indices. Choose integers $d_j$ and isomorphisms
$a_j:A\simeq P_j[d_j]$.

Let $t_j:F(P_j)\to B$ be the adjoint transpose of $s_j$.
`ShiftedEnd.generator` forms the homogeneous arrow $x_j$ of degree $d_j$
by the composite

$$
 B\xrightarrow{e^{-1}} F(A)\xrightarrow{F(a_j)} F(P_j[d_j])
 \simeq F(P_j)[d_j]\xrightarrow{t_j[d_j]} B[d_j].
$$

With $R_A$ and $R_B$ the rings of shifted endomorphisms and $F_e$ the
ring map induced by $(F,e)$, `ShiftedGeneratorsStatement` asserts that

$$
 (y_j)_j\longmapsto \sum_j x_j F_e(y_j)
$$

is a bijection from $\prod_j R_A$ to $R_B$. Coefficients occur on the
right in the multiplication convention of `ShiftedEnd`. No commutativity
of the two rings is assumed.

This auxiliary form of the direct sum argument is motivated by the
cohomological action in Ngô, *Le lemme fondamental pour les algèbres de Lie*,
§§7.4–7.5 (in particular Proposition 7.5.1, printed p. 122). In the
Künneth application one uses pullback for $F$ and a decomposition of the
direct image of the unit into shifts. The arbitrary isomorphisms $a_j$
allow such a decomposition to be transported across a base change.
