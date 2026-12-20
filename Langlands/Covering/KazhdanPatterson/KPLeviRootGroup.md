# Locally compact groups of determinant roots

For an adelic covered Levi block $G_i$ with projection $p_i$, `blockRootGroup`
is the subgroup of $G_i\times\mathbb A_K^\times$ given by
$t^n=\det p_i(g)$. The homomorphism `blockRootProjection` forgets $t$.
It is continuous and maps onto the determinant-power subgroup by the
existence of a root in the definition of that subgroup.

`blockRootGroup_topology` transfers the topological properties of the
lower rank cover by `fullBlockHomeomorph`. The ideles have the required
properties by the closed embedding of units into the product of the ring
and its opposite. The root equation is a closed condition since both
maps to the ideles are continuous. Thus the group of pairs is Hausdorff,
locally compact and second countable. `coveredLevi_topology` obtains the
same properties for the covered Levi by taking the inverse image of the
closed linear Levi.

For positive ambient rank and `KPMezoAssumptionOne`,
`compactBlockTest_of_integrated` gives `HasCompactBlockTest` for the
restrictions to all power subgroups of an isometric representation on a
nontrivial complex Hilbert space with continuous orbits and compact
integrated action for Haar measure. It uses `surjective_enlargedPowerProduct`
from `KPLeviAdelicGeneration` and `blockCentralizerProduct.compactBlockTest`
with these groups of pairs. This derives the block tests without a
closedness assumption on the image of the idele power map.
