# Detecting a neutral subgroup by its tangent space

`neutralTangent` proves `Langlands.Stabilization.Singular.NeutralTangentStatement`.
The reason for using characteristic zero is Cartier smoothness of the closed
subgroups and of their intersection. The comparison allows one to identify
connected centralizers after comparing fixed Lie subspaces, as needed for
integral conjugacy in Kottwitz, *Stable trace formula: elliptic singular terms*,
Proposition 7.1, pp. 385–387. It is an internal consequence of the following
facts about group schemes.

Let $Z,W$ be closed subgroups of a finite-type affine group $G$ over $k$.
The tangent image of either subgroup after field extension to $K$ is the
$K$-span of its original image under $v\mapsto 1\otimes v$, transported by
`Lie.schemeScalarExtension` (`tangentSubmodule_baseChange`). A vector $v$
lies in a subspace $V$ if $1\otimes v$ lies in the extended subspace, by
`Lie.AdBaseChange.mem_of_one_tmul_mem_baseChange`. Consequently equality of
the two tangent images over $K$ implies equality over $k$.

The scheme-theoretic intersection $J=Z\cap W$ has the same tangent space as
both groups, by testing membership on dual numbers. By `affineCartierSmooth`
all three groups are smooth. The closed immersion $J\to Z$ is open by
`isOpenImmersion_of_fullLie`, since the inclusion is surjective on tangent
spaces. Thus $J^\circ$ is a connected open subgroup of $Z$ and maps onto
$Z^\circ$. The argument for $W$ is identical. This proves
`neutralRange_of_lie_eq`, an equality of subgroup functors on all test schemes.
Finally `neutral_iff_range` identifies the definition of a neutral representative
with equality of its range to that of the identity component of any smooth
affine representative. The isomorphisms used here come from uniqueness of
representatives and `IdentityComponent.isoOfIsOpenImmersion`.
