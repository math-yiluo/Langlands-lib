# Factoring homomorphisms from the band through finite levels

T. Kaletha, *Global rigid inner forms and multiplicities of discrete
automorphic representations*, `kaletha-global-rigid-inner-forms-2018`,
PDF SHA-256 `01d4056abd3b3319414a2125bf8b648b8236896048c83cd865e39eecd0ca1725`,
§3.6 p. 42, uses continuity to factor the restriction of a rigid cocycle
through a finite level. This module proves the group theoretic assertion
for [the band](Band.md) over $\bar F$ with any discrete target group.
The namespace is `Langlands.Endoscopy.Rigid.Global`.

## Lifting points

`Index.common` intersects the open normal subgroups, multiplies the
orders and takes the union of the sets of places. This supplies common
upper bounds. For $i\le j$, inflation $M_i\to M_j$ is injective.
A point of $P_i(\bar F)$ therefore defines a character of the image
subgroup in $M_j$. The algebraically closed field $\bar F$ of
characteristic zero has all roots of unity of order the exponent of
$M_j$. Mathlib's `MonoidHom.domRestrict_surjective` extends the character
to $M_j$, proving `LevelPoints.transition_surjective`.

Fix a point $a$ at $i$. In the product of all the finite point groups let
$T_j$ impose $x_i=a$ and $x_k=p_{kj}(x_j)$ for all $k\le j$. These sets
are closed and decrease under refinement. To see that $T_j$ is nonempty,
take a common upper bound of $i,j$, lift $a$ to that level and project
its lift to every lower index. Set all other coordinates to one.
Compactness gives a point of the intersection. Its coordinates are
compatible, establishing `proj_surjective`.

## Discrete targets

For a locally constant homomorphism $f$ the complement of its kernel
is compact. It is disjoint from the intersection of the closed kernels
of the projections since their intersection contains only the identity.
Directedness and compactness make it disjoint from one such kernel.
Thus $\ker p_i\subseteq\ker f$ for some surjective projection $p_i$.
Choosing a right inverse to $p_i$ and applying the kernel inclusion
gives the factorization `exists_factor_of_locallyConstant`.
