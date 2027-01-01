# Testing two prescribed local classes

For a smooth $G$-module $X$ and a smooth $H$-module $M$, `HasCopy X M`
means that an atom in the restriction of $X$ to $H$ is isomorphic to $M$.
The atom formulation comes from [`Blocks.atom_iff`](../Blocks.lean#L76).
It permits testing membership in an isotypic block without choosing a
representative of every irreducible class simultaneously.

`simultaneous_copies` concerns a Hausdorff totally disconnected topological
group $G$ and two compact open subgroups $H,J$ with invertible pro-orders
over the coefficient field. Given any simple objects of the two local
smooth categories, there is a single smooth $G$-module containing both
prescribed copies on restriction.

Take the product of the two compact inductions. Intersecting stabilizing
open subgroups for its two coordinates proves smoothness. For either
coordinate, the map into compact induction in
[OpenAdjunction](../../Induction/OpenAdjunction.lean#L184) is injective by
`eval_unitFunction_one` there. Including the coordinate thus gives an
injective intertwiner. In `copy_of_embedding` its image supplies a
nonzero vector in the full isotypic block by `Blocks.copy`. Apply
[`intersect_atom`](../FlatCover.lean#L22) to this block twice and read
off the isomorphism using `Blocks.atom_iff`. No finite dimension assumption
on the smooth ambient module is needed.
