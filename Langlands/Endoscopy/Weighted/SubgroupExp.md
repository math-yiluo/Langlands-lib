# Haar comparison on open subgroups

`RationalLie.SubgroupExp X G` records an open additive subgroup $U$ of $X$
and a function $f:X\to G$. On $U$ the function is continuous, is injective,
and carries addition to multiplication. Its image of $U$ contains a
neighborhood of the identity. These conditions isolate the group and measure
arguments needed for local exponential charts. There is no series condition
in this structure.

The addition law at zero gives $f(0)=1$ by cancellation. The construction
`transport` changes both coordinates by topological group isomorphisms, and
`prod` takes the product of two such charts. For `post`, let $j:G\to H$ be
a continuous open homomorphism injective on an open subgroup $W$. Restrict
the source to $U\cap f^{-1}(W)$. This is an open additive subgroup, and its
image under $j\circ f$ equals $j(f(U)\cap W)$, a neighborhood of the
identity. The new function agrees with the composite everywhere.

## From a subgroup to a measured chart

`open_hom` uses the open mapping theorem for a continuous surjective
homomorphism from a sigma-compact topological group onto a locally compact
Hausdorff group. When the image contains an identity neighborhood, the
image subgroup is open and locally compact, so one can first apply the
theorem to the range restriction and then compose with the open inclusion.

For `chart`, the open subgroup $U$ of a second countable locally compact
Hausdorff additive group is sigma-compact. Applying `open_hom` to $f|_U$
with the group operation written multiplicatively proves that the restriction
is an open embedding. This supplies the inverse continuity for the open
partial homeomorphism on $X$.

`volume` compares an additive Haar measure $dx$ on $X$ and a Haar measure
$dg$ on $G$. Pull them back to $U$ along the inclusion and the restriction
of $f$, respectively, writing the target group additively for the second
pullback. Both maps are open embeddings, so both pullbacks are additive
Haar measures. Haar uniqueness on open sets gives a single positive real
factor $c$ such that

$$dg(f(A)) = c\,dx(A)$$

for every open $A\subseteq U$. In Lean the comparison uses the open
preimage of $A$ in the subtype $U$ and the two comap formulas for
measurable embeddings. When the measures already agree on such images,
`measured` packages `chart` with the required identities as a
`CentralProjection.MeasuredExponential`.
