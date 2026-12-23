# The support summands in the stalk filtration

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §7.6.2 and pp. 131–132, uses a decomposition by support on the rows of the spectral sequence. `SupportRowLayersStatement` gives a criterion for the comparison of filtration layers at a point of one support. Its finite partially ordered set models the supports ordered by inclusion.

`PerversePartition` says that in each perverse degree the inclusions and projections of the indicated retracts are pairwise orthogonal and sum, as projectors, to the identity. For a chosen index $i$ and integer $k$, suppose ordinary stalk cohomology in degrees $m\ne-k$ vanishes on all pieces except those indexed by $t>i$. In the intended application $k$ is the dimension of the chosen support and the point is generic on it.

Assume the finite-dimensional total stalk and the full rows have scalar-compatible exterior actions. The vector space splitting of the total stalk into rows indexed by $j$ of degree $-j$ must have triangular generators with the given diagonal actions. These actions lower the perverse index and commute on generators with the row projectors.

Then each summand row receives a scalar-compatible action lowering the perverse index. `RowRestriction` identifies each operator with inclusion followed by the corresponding full-row operator and projection. The conclusion `SupportLayers` gives a bounded filtration whose layers at $j\ne k$ in the filtration range are the direct sums of the rows for $t>i$. At $k$ the row belonging to $i$ is an exterior-linear retract of the layer. This follows by applying the stalk functors to the partition identities and using the vanishing to discard the other terms. It makes no freeness assumption on the pieces.
