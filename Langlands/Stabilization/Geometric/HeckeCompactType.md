# Finite compact type on a height component

Arthur, *A stable trace formula. I. General expansions*, §1, pp. 13–14,
uses the Hecke test space with a compact subgroup at infinity.
`HeckeCompactTypeStatement` derives a finiteness property for integration
against compact groups that can act also at finite places.

Let $T$ be geometric tests on the height domain over $V$ with central
character $\zeta$. Choose an archimedean compact $H$ as in `ArchCompact`,
a component $j$, and a compact subgroup $K$ of its height group $X$.
`ContainsProjection` requires that each $k\in K$ agree at all infinite
places simultaneously with some $b\in H_j$. There is no requirement
that $b$ belong to $K$.

Let $f\in T$ be smooth in the sense of `SmoothOnDomain`, compactly
supported modulo the central torus, and of finite two-sided type with
respect to $H$. Write $f_j$ for its restriction to $X$. Then the span of
$$
 x\longmapsto f_j(k_1 x k_2),\qquad k_1,k_2\in K,
$$
is finite dimensional over $\mathbb C$. The same holds for the span of
$x\mapsto f_j(k^{-1}xk)$ with $k\in K$. The second conclusion applies
to the compact conjugations used in the normalized constant term.
