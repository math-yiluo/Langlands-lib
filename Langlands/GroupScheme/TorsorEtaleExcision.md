# Torsor excision along an elementary Nisnevich square

`FppfTorsor.EtaleExcisionStatement` states the following gluing principle.
Let $G \to H$ be a morphism of group schemes over $S$ which is an open
immersion, with $H$ affine over $S$. Let $U\to S$ be an open immersion and
$D\to S$ étale. Suppose that the pullback of $D$ to the reduced closed
complement of $U$ is isomorphic to that complement via its projection.
For any cartesian square with projections $i:K\to U$ and $j:K\to D$,
the functor `restrictPatch G i j` is an equivalence of groupoids. This
includes both gluing of objects up to isomorphism and unique gluing of
compatible arrows. Taking the identity of an affine $G$ gives the affine case.

The statement is an internal application of descent to the groupoid
`FppfTorsor.Patch`. Here is the mathematical reason for the hypotheses.
On $D\times_S D$ the diagonal is open by étaleness and covers everything
outside the inverse image of $U$ by the complement hypothesis. The identity
along the diagonal and the transition through the torsor on $U$ therefore
specify the missing self-intersection datum. On the triple product the
same open cover by the inverse image of $U$ and the small diagonal tests
the cocycle. For effectivity one can extend the local torsors to $H$ as
sheaves, use affine descent for the resulting spaces, and descend the
original torsors as compatible open subschemes. This reasoning only uses
affineness of the ambient group. The statement imposes no quasi-compactness
condition on the open subgroup and no flatness condition on $H$.

This file states the equivalence. It contains no proof of it.
