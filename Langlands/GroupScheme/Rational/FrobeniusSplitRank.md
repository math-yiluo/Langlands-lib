# Split rank from a Frobenius-equivariant quotient of geometric points

`Langlands.GroupScheme.FrobeniusSplitRankStatement` concerns a smooth affine
group scheme $G$ over a finite field $k$ of order $q$ and characteristic $p$.
Let $K$ be an algebraic closure of $k$, and let $\sigma$ be its automorphism
$a\mapsto a^q$ over $k$. Let $\Omega$ be any algebraically closed field of
characteristic $p$ and $I$ a finite set. The field $K$ lives in the universe of
$k$, while $\Omega$ and $I$ may live in another universe.

Suppose a subgroup $H$ of $G(K)$ admits a surjective abstract homomorphism
$\pi:H\to(\Omega^\times)^I$ satisfying both of the following properties.

* Each element of the kernel is killed by a power of $p$.
* For each $x\in H$, the point $\sigma x$ belongs to $H$ and
  $\pi(\sigma x)=\pi(x)^q$.

The conclusion is $|I|\leq\operatorname{splitRank} G$, with the split rank
taken over $k$. The hypothesis on the kernel is elementwise. The statement
requires neither a uniform exponent nor an algebraic realization of $\pi$.

## Origin of the criterion

This is an internal criterion for `Facet.GeometricResidualModelStatement` in
`Langlands.Endoscopy.Weighted.FacetGeometricResidualModel`. The split rank of
the residual group can be tested on each split subtorus. Its geometric points
are a product of multiplicative groups, with Frobenius acting by the $q$-th
power. A reduction comparison on geometric points can therefore supply the
hypotheses with $G$ the special fibre, even when the fields on the two sides
live in different universes. The criterion separates the construction of the
reduction comparison from the finite-field argument. Its mathematical basis
is passage from a solvable subgroup to the torus quotient of the neutral
component of its Zariski closure, using
`splitRank_eq_of_perfect_field_unipotent_quotient` for the rank comparison.
