# Reproduction of normalized Levi slices by single-block averages

Suppose a continuous complex function $\varphi$ on the adelic general linear
group is fixed on the right by an open finite level and has finite-dimensional
right orbit span under the standard maximal compact subgroup.
`hasReproducingBlockAverages_normalizedSlice` proves `HasReproducingBlockAverages`
for its normalized Levi slice at any standard compact point $k$.

At finite places `singleFiniteBlock` embeds one block into the ambient group.
Take the inverse image under this embedding of the intersection of the standard
integral subgroup with the conjugate by the finite component of $k$ of the
stabilizing level. Choose a compact open subgroup inside that inverse image.
Integrality ensures that the Levi half-character contributes one, and conjugation
moves the finite action past $k$ into the stabilizer. This proves
`exists_normalizedSlice_level` for every Levi argument at once.

At infinity the construction adapts the stable space of normalized slices in
`compactAveragedSectionSlices` to a single active block. By
`finiteDimensional_span_normalizedSlice` this space is finite dimensional.
Its stability follows from `normalizedSlice_mul_blockCompactLevi`, and
continuity of the orbit evaluations follows from continuity of each slice.
The finite weights are dense by `dense_finiteWeights` for the faithful
compact complex representation. This puts the normalized weights of
`CompactSmoothAverage.exists_normalized_weight` in their closure, so
`compactWeightFiniteIdentity` yields one finite weight reproducing the entire
space. This proves `exists_normalizedSlice_weight`, uniformly even in $k$.

Multiplication in one block agrees with updating that coordinate by right
multiplication. Thus `levelCompactAverage_eq_self` combines the two results
for all one-block restrictions at the chosen $k$.
