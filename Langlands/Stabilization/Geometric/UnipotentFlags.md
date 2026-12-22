# The flags in the stable expansion

Arthur, *A stable trace formula I. General expansions*, §10, pp. 139–140,
substitutes a stable expansion for the contribution of each proper endoscopic
group in (10.12). Before applying Lemma 10.2 the terms are indexed first by
an endoscopic group and then by a Levi in that group. This module gives the
corresponding finite sum at the identity part, including the full Levi. The
full Levi accounts for the elliptic term when the entire residual is expanded.

For a coefficient case at $V$, a part $p$ and an enlargement to $S$,
`CoefficientCase.StableLevel` chooses the Levis, Weyl orders, enlarged
coefficient systems and identity parts from `UnipotentProducts`. It also
specifies the stable weighted orbital integrals $s$ at $S\setminus V$ for
proper Levis. The integral for the full group is its stable unweighted
orbital integral. `OrbitalLevis.enumerate` supplies a finite enumeration
for these sums.

`Dist` retains precisely the residual occurrences of the enlarged product
expansion. `stableVector` sums their images at $V$ with their Weyl weights,
residual coefficients and stable integrals. The name indicates the intended
expansion. Stability needs further hypotheses about the sources and induction.
`contribution` takes this vector in the quasi-split case and zero otherwise,
as proved by `contribution_eq` and `contribution_eq_zero`.

For `IdentityAuxiliaries` with stable levels $K_e$ on the proper auxiliaries,
`Flag` is the disjoint union of the distinguished occurrences on each $K_e$
and those on the original group when quasi-split. On the proper side the
weight includes the outer endoscopic weight and the image is projected to
$p$ by the auxiliary transfer. `sum_flags` assumes that the old residual on
each proper auxiliary equals its `stableVector`. It substitutes these identities
in `properSum_eq_project`, distributes projection and scalar multiplication
through each sum using `map_stableVector`, and appends `contribution` by the
disjoint union formula. It requires no residual identity on the original group.
