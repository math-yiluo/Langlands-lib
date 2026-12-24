# Compact types in discrete series of a possibly disconnected group

Let $G$ be a linear real reductive group with a compact Cartan subalgebra
and maximal compact subgroup $K$. Fix a matrix representation $\tau$ of
$K$ on $\mathbb C^d$. It may be reducible. Consider the set $Q$ of
irreducible discrete series of $G$, in the sense of
`RealReductiveGroup.IsIrreducibleDiscreteSeries`, which admit a nonzero
$K$-intertwiner from $\tau$.

`FullDiscreteTypesStatement` says that a finite subset of $Q$ represents
all its members up to unitary equivalence. No connectedness or inner type
hypothesis on $G$ is required. The compact Cartan hypothesis makes the
norm-one subgroup all of $G$, so unitarity on that subgroup suffices here.

This is a derived step in the argument for Mœglin and Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, IV.3.4 (1),
p. 461. For application to a cuspidal Levi, the group in the statement is
the norm-one Levi and $\tau$ can be restricted from the ambient compact
group. A discrete series of $G$ contains a discrete series of its identity
component. Since $K$ meets every component, projection onto that constituent
preserves nonzero detection after restricting $\tau$. Connected discrete
series finiteness then bounds the possible constituents. Finite-index
induction bounds the full representations over each constituent.
