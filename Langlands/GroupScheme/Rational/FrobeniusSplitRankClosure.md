# Descending the Zariski closure of a geometric subgroup

Write $K$ for an algebraic closure of the finite field $k$, and $\phi$ for
arithmetic Frobenius over $k$. For a smooth affine group $G/k$, suppose
$H\le G_K(K)$ satisfies $\phi(H)\subseteq H$. The lemma `exists_closure` in
`Langlands.GroupScheme.FrobeniusSplitRank` constructs a smooth closed subgroup
$D\hookrightarrow G$ over $k$ whose image on geometric points is the group of
points in the Zariski closure of $H$.

For each $x\in H$ and $\sigma\in\operatorname{Gal}(K/k)$, take finitely many
algebra generators of the coordinate ring of $G$ and evaluate them at $x$.
On this finite set of values, `exists_frobenius_pow_eq_on_finset` identifies
$\sigma$ with a nonnegative power of $\phi$. Equality on the generators gives
$\sigma x=\phi^n x$ for some $n$, hence $\sigma x\in H$ by induction
(`conjugate_mem`). The exponent may depend on $x$. This explains why forward
stability suffices, even for the inverse automorphism.

On the underlying space of $G_K$ the coefficient map is continuous and takes
the location of a point $x$ to that of $\sigma x$. It therefore preserves the
closure (`closure_stable`). Apply `rationalPointClosureSubgroup` to obtain a
smooth closed subgroup $Z$ over $K$ representing that closure. The criterion
`mem_range_of_location_mem` identifies its rational image with the points
whose locations lie in the closure. The rational image of its Galois transport
is the same by the preceding stability for $\sigma$ and $\sigma^{-1}$.
Both sources are smooth, hence reduced. Thus
`SubgroupFunctor.range_le_of_algClosed_points` in both directions gives equality
of the subgroup functors. The closed subgroup descends by
`Descent.GaloisInvariantClosedSubgroup.exists_descent`. Smoothness descends
along the field extension, and the comparison isomorphism recovers the
required rational image.

Two density lemmas explain how to use this image. For `dense_of_closure`,
all points of $H$ lift along the closed immersion $D_K\hookrightarrow G_K$.
The whole image of the immersion is in the closure of the locations of its
rational points by `range_left_subset_closure`, and each such location is
already in the closure of $H$. The embedding formula for closure now gives
density of the lifted points in $D_K$. For `dense_of_open`, take a closed
subgroup whose inclusion is also open. The preimage of a dense set is dense
under this open map, and each rational point with location in the subgroup
lifts to a rational point of it. This applies in particular to the neutral
component.
