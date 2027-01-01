# Compatible heights and the two spectral twist factors

`LeviSpectralHeightsStatement` combines the normalization and projection rules of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, IV.1.1, pp. 425–427, with the simultaneous twisting of the ordinary and twisted representation in IV.1.2, p. 428. It describes rational Levi spaces over $\mathbb R$ in the component of an automorphism of finite geometric outer order.

Fix a base twisted Levi $A$ and an enumeration of the twisted Levis above it. For each member $B$, choose a split chart $D$, consisting of a split center for the restricted twist and real coordinates on its parameter space. `SplitChart.RealHeight` packages

* the group height $b$ characterized by invariant rational characters,
* a space height $K$ in left coordinates at $z_B$ with $K(xz)=b(x)+K(z)$,
* a `Height` on the rational twist of the ordinary Levi with group and space values given by the real inclusions of $D(b(x))$ and $D(K(z))$ in complex coordinates.

Given split centers for the base and ambient group, an ambient group height $h$ and a constant $c$ in its target, there is a base space height $F$ and a family satisfying `LeviEnumeration.HasSpectralHeights`. This requires the three normalization laws for $F$ relative to $c+h$, extension of $F$ by projection to each larger space, and compatibility with projection to $c+h$ throughout. The family is unique for each such $F$.

For every such family, `LeviEnumeration.TwistsAgree` compares two members related by a rational normalizer $g$ of $A$. Assume that the parameter map is orthogonal in the chosen charts and $u$ is its induced complex isometry. For every complex parameter $t$ the following two equalities hold.

1. The group character for $ut$ on the target at $gxg^{-1}$ equals the group character for $t$ on the source at $x$, with both ordinary Levis embedded in the ambient group.
2. The exponential of the space height paired with $ut$ at $g\gamma\theta(g)^{-1}$ equals the corresponding exponential for $t$ at $\gamma$.

Both use the complex bilinear pairing in `Height.exponential`. The equalities follow from transport of the real heights and preservation of this pairing. The orthogonality condition enters the comparison of factors only. The existence and uniqueness assertions for a given base height use arbitrary real charts.
