# Changing the representative of a component

`DescentCycleTransportStatement` states a compatibility implicit in the
component reduction of Mœglin–Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. 1, III.6.1, pp. 377–379. The restriction-of-scalars
argument selects a geometric component and the orbit of ambient factors
that supports it. The compatibility formulated here is derived from the
Galois actions and the description of those factors by absolute root sets.
This module states it without proof.

Fix a realized row over a number field. Let $i,j$ be simple vertices of the
second diagram such that the **set** of simple indices in the component of
$j$ is the image of that of $i$ under $\sigma$. Taking $\sigma=1$ allows
any new vertex of the same component. The first conclusions are that
`W.gal σ` carries the support at $i$ onto the support at $j$ and that every
scale profile holds at one vertex exactly when it holds at the other.

For any two valid cycles at these vertices, their indexing sets admit an
equivariant bijection identifying **equal** absolute root sets and preserving
mass. Under this bijection the $\sigma$-translate of the distinguished
cycle at $i$ corresponds to the distinguished cycle at $j$. The factor at
$j$ is a twist translate of the Galois image of the factor at $i$. The power
is allowed to vary because a cycle can contain several factors. This
formulation imposes no invariance of a chosen chamber under `W.gal`.

The period, diagram shape with return order, relative multiplicity and
total dimension agree. Consequently the saturation tests agree for every
kind and dimension. Existence of the cycles at positive cost is the separate
statement `DescentCyclesStatement`.
