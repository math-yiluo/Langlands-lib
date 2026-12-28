# Common right level and finite decomposition modulo the centre

These elementary topological group arguments prepare a finite product expansion of the extra Hecke tests used with the unramified product coordinates of Arthur, *A stable trace formula I*, §10, pp. 139–140. They apply to an arbitrary group homomorphism acting on the left and a character with values in the complex units.

`periods f` is the subgroup of right translations preserving `f`. For a locally constant equivariant function with nonzero locus contained in translates of a compact set, `isOpen_periods` proves openness. The tube lemma gives a uniform identity neighbourhood preserving values on the compact set. Equivariance propagates the equality to all nonzero points. Intersecting with the inverse neighbourhood also handles zero values.

For a finite product, `axis` intersects the inverse image of a subgroup under insertion in one coordinate with a given local level. Open periods and compact open local levels give compact open intersections. The product lies in the original subgroup, as is seen by multiplying the individual insertions over a finite set of coordinates.

`cell` is the saturation of a right level coset under the left translations. Such cells are equal whenever one contains the other's base point, and they are open for an open level. `mem_of_cells` reduces membership in a subspace to the separate cell restrictions. Cover the compact set by finitely many cells and remove duplicate cells. Every point of nonzero value belongs to exactly one retained cell, giving a finite sum. No discreteness of the central subgroup is used.
