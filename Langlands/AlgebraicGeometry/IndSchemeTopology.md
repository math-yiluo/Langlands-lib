# Geometric points of a sequential ind-scheme presentation

Let $P$ present a functor $F$ on commutative $K$-algebras by a sequence
of schemes $X_n$ over the field $K$. For each $n$, `StagePoints` is
$X_n(K)$, and `stageValue` sends a morphism from $\operatorname{Spec} K$
to the image of its unique point. Give $X_n(K)$ the topology induced by
this map from the Zariski space $|X_n|$.

`Langlands.IndSchemePresentation.geometricTopology` gives $F(K)$ the
final topology for the maps $X_n(K)\to F(K)$. It is a topology attached
to $P$. The construction uses the supremum of the coinduced topologies
in Lean's ordering of topologies.

`GeometricTopologyStatement` works over an algebraically closed $K$.
It states that $U\subseteq F(K)$ is open precisely when its inverse image
at every stage is cut out on rational points by an open of $|X_n|$.
If the stages are of finite type and each $X_n(K)$ is finite, then $F(K)$
is discrete and $P.\mathrm{dim}$, the supremum of the stage dimensions,
is at most zero. It equals zero if $F(K)$ is nonempty.

This is an internal topological criterion for the study of components
and dimension of local Picard functors. Finiteness is imposed separately
at each stage, so it need not hold for the union.
