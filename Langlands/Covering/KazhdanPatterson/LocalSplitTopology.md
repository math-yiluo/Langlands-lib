# The group topology from an open local splitting

`LocalSplitData` gives a homomorphic lift of an open subgroup of the
base topological group. For each element of the extension, it assumes
that conjugation sends a sufficiently small identity neighborhood in
the lifted subgroup back into that subgroup.

The images of the identity neighborhoods in the open subgroup form a
group filter basis. The inverse and multiplication conditions follow
from the homomorphic lift. For conjugation, intersect the neighborhood
given by the local conjugation hypothesis with the inverse image of the
desired neighborhood under conjugation in the base. The projection is
injective on the lifted subgroup, so membership can be checked there
after projecting.

`LocalSplitData.topology` is the topology of this basis.
The lift maps the identity neighborhood filter onto the new identity
neighborhood filter. The projection maps it onto the base identity
neighborhood filter, so the projection is continuous and open.
On any translate of the lifted subgroup, the projection is injective,
which proves `LocalSplitData.isLocalHomeomorph_projection`.
The lifted open subgroup is also closed. When the base is Hausdorff,
this makes the identity closed in the extension. Compact neighborhoods
in the base give compact neighborhoods in the translated charts.
If the base is totally disconnected, each connected component of the
extension lies in one such clopen chart and is a singleton.

Kazhdan and Patterson, *Metaplectic forms*, §0.1, printed p. 43
(PDF p. 10), construct the topology by translating the topology
on an open splitting. This construction uses the open splitting and
local conjugation as inputs.
[DOI 10.1007/BF02698770](https://doi.org/10.1007/BF02698770)
