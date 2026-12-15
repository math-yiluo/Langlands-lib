# From genuine local models to the archimedean action

`kpGenuineArchimedeanFactor_of_sphericalLine` applies `kpDiscreteArchimedeanFactor` to the given genuine representation using the bound in `KPDiscreteSphericalLineStatement`.

For each finite place, `exists_kpTwistedFactorSplit` identifies the topological group of that coordinate with the twisted local extension carrying its splitting topology. In the latter group, intersect a compact neighborhood with the prescribed neighborhood and choose an open subgroup inside. It is closed and hence compact. Its preimage under the equivalence gives the required compact open subgroup in the original coordinate.

`kpDiscreteFiniteComponent` gives an irreducible admissible isotypic model in the twisted coordinates. Pulling it back along the equivalence preserves admissibility. Every original intertwiner still intertwines because `kpFinitePlaceAdelicEmbedding_apply` identifies the composite local embedding. The same ranges therefore prove density, and the same nonzero map proves occurrence.

The tame places with open lifted level are cofinite. At each such finite place `isCompact_kpLiftedLevel` gives compactness. By `fixedVectors_comp_eq_map` the fixed subspace for the pullback equals the one for the image subgroup in the twisted model. Its dimension is at most one by the spherical bound, since `kpFinitePlace_genuine_of_isotypic` gives the required coefficient character. These facts supply the local hypotheses of the archimedean factor criterion.

`kpGenuineArchimedeanFactor` uses `kpDiscreteSphericalLine` to supply the bound, giving the conclusion for a genuine discrete representation without additional model hypotheses.
