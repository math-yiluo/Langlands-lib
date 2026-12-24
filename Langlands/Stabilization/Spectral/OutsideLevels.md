# Reconstructing the adelic level from one outside product

Fix compact open subgroups \(L_p\) at the finite places of a number
field. Suppose that for one finite set \(S\) the subgroup with trivial
infinite and \(S\)-coordinates and coordinates in \(L_p\) elsewhere
is the image of a compact open subgroup \(K\) of the away group.
`AdelicLevels.ofOutside` constructs `AdelicLevels F G` with local levels
exactly \(L_p\). This derives the level data used by `OutsideLabel`
from the product equality in `CanonicalSelectedTrace.outside`.

Projection to the away group is continuous by the decomposition at
the infinite places and \(S\). Membership in \(K\) after projection
is exactly the family of conditions away from \(S\). Intersect its
open preimage with the finitely many remaining open conditions to get
`isOpen_allFinite`. By `tendsto_truncate`, the inverse of a finite
truncation of an adele times the adele tends to the identity. For some
truncation this product satisfies every finite level condition. Outside
the truncation its coordinates are the original ones, giving `eventually_mem`.

With infinite coordinates fixed to the identity, the set satisfying
all finite level conditions is closed. The same decomposition puts it
inside the product of the compact set of omitted coordinates and the
image of \(K\), proving `compact_finiteProduct`. For each finite \(T\),
restrict to the closed away group for \(T\). Openness follows from
`isOpen_allFinite` and compactness from the closed embedding. The image
is the prescribed outside product by its coordinate description.
