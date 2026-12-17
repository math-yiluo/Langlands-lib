# Vector bundles on a Cartier square

In `Langlands.AlgebraicGeometry.BundlePatch`, `Bundle S` is the full
subcategory of sheaves of $\mathcal O_S$-modules admitting local bases
with finite index sets. The cardinality of a basis can vary with the
open set. The functor `pull` uses the usual pullback of modules and
`Langlands.Scheme.Modules.pullbackFiniteLocalBasisRank`.

Consider the diagram $U\leftarrow K\rightarrow D$ over $S$ in
[`FppfTorsor.IsCartierPatch`](../GroupScheme/TorsorCartierPatch.md).
Here $U$ is the open complement of an effective Cartier divisor $Z$,
$D\to S$ is affine and induces an isomorphism over $Z$, the inverse
image of $Z$ in $D$ is an effective Cartier divisor, and
$K=U\times_S D$ via the two displayed arrows.

`Patch i j` consists of bundles $E_U,E_D$ and an isomorphism
$i^*E_U\simeq j^*E_D$ on $K$. A morphism is any pair of linear maps
whose restrictions commute with the isomorphisms. `restrict i j`
uses the two module pullbacks and the comparison `overlapIso` coming
from equality of the composite maps to $S$.

`CartierStatement` asserts that `restrict i j` is an equivalence for
each such square. In particular, it asserts uniqueness and existence
of gluing for compatible linear maps as well as existence up to
isomorphism for objects. This module formulates the statement.

The formulation combines the geometry of `IsCartierPatch` with the
restriction functor in the
[finite projective module statement](../CommutativeAlgebra/BeauvilleLaszlo/VectorBundle.md).
On an affine open with regular equation $t$, the four rings have the
form $A,A[1/t],B,B[1/t]$, with $t$ regular in $B$ and $A/tA\simeq B/tB$.
This includes the completion square and allows more general affine
neighbourhoods, as needed for formal discs in families. Neither the
base scheme nor the affine neighbourhood carries a Noetherian hypothesis.
