# Principal indicators and the matching linear trace

`kpPrincipalTraceBound` proves `KPPrincipalTraceBoundStatement`. Take rank $r+1$ and residue cardinality $q$. For a given Haar measure on the linear center there is a Haar measure on the covering center with the following property. Fix a faithful coefficient character, Haar measures on both groups, and an irreducible square-integrable linear representation. In each compact open subgroup on which projection is injective, let $J$ be the part projecting into the principal subgroup of depth $2m$.

For all sufficiently large $m$ the indicator of $J$ has a linear match simultaneously for every central character with open kernel. Its covering trace on any admissible representation is the positive volume of $J$ times the dimension of the $J$-fixed space. The absolute value of the matching linear trace is at most
$$
\operatorname{vol}(J) C q^{m(r+1)r},
$$
where $C$ is independent of the initial compact open subgroup and $m$.

This local estimate for the finiteness argument of Flicker and Kazhdan, *Metaplectic correspondence*, §§22–23, follows from three separate bounds and identities. The subgroups eventually project inside the neighborhood in `kpSmallCentralMatching` and the determinant power subgroup. This supplies simultaneous central matches and an orbital match after division by the number of roots of unity. `kpMatchedTraceDensity` writes the linear trace as a constant times the integral of the density over $J$, allowing for the change from pushforward Haar to the chosen linear measure. The triangle inequality and `kpCoverPrincipalBound` give the estimate. The exact covering trace follows from `Character.distribution_subgroupIndicator`.
