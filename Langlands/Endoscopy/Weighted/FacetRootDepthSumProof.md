# The total depth bound from the adjoint determinant

`facetRootDepthSum` proves `FacetRootDepthSumStatement` by comparing
coordinates of the inverse adjoint. No word normalization or prime bound is
needed for this comparison.

`RootDepthSum.compare` takes a square matrix $M$ of determinant one and two
families $f,g$ of rational shifts. Assume
$\operatorname{ord}M_{ij}\ge f_j-g_i$. In the determinant expansion the
product indexed by a permutation $\sigma$ has valuation at least
$$
\sum_j (f_j-g_{\sigma(j)})=\sum_j f_j-\sum_i g_i.
$$
Multiplication by the sign preserves this bound. The ultrametric inequality
preserves it under the sum, so it is at most the valuation of one, giving
$\sum f\le\sum g$. The finite product and sum estimates are proved by
induction and allow entries equal to zero.

Choose an integral basis of the character lattice and evaluate the toral
coordinates on that basis. Together with the root coordinates these give
a linear equivalence $e$ from the absolute Lie algebra to a space of
functions on the disjoint union of the basis indices and the roots.
`PositionDescent.toral_bound_iff` reduces the toral inequalities to exactly
these coordinates. Extend each root offset by zero on the basis indices.
Use the extended offsets of $v$ as $f$ and those of $q$ as $g$.

Let $M$ be the matrix of $\operatorname{Ad}(z^{-1})$ in $e$. The $j$-th
coordinate vector satisfies the original chart bound at depth $f_j$.
Applying the assumed containment to its image by the inverse adjoint gives
the desired entry bounds, since applying $\operatorname{Ad}(z)$ returns
the coordinate vector. The determinant of $M$ is one by invariance under
conjugation and the triviality of the adjoint determinant character
(`Lie.connectedReductiveAdjointDeterminant` and
`Lie.adjointDeterminantCharacter_val`).

The comparison gives $\sum f\le\sum g$. `RootDepthSum.total_zero`
transports the roots to the split pinning and reindexes by negation, so
the sum of $v(\alpha)$ is its own negative and hence zero. Removing the
zero toral terms gives $0\le\sum_a q_a$.
