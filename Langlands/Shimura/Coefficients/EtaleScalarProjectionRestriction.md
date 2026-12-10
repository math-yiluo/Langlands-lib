# Restricting a weighted scalar projection square

`scalarProjectionLegIso` compares the two inverse images of a module sheaf along a commuting square. The final inverse image uses an isomorphic coefficient sheaf on the restricted base.

`scalarProjectionLegIso_projection` pastes this comparison with the scalar projection. It uses compatibility of successive scalar projections with a commuting square and naturality in the coefficient comparison.

`scalarProjection_intertwine_of_inverseImage` lifts a weighted identity of two scalar projection composites when inverse image is injective on the relevant sheaf maps. The proof restricts both composites to the common base, applies the scalar extension comparison on the source, and evaluates the two leg comparisons using `scalarProjectionLegIso_projection`. Cancellation of the source and target isomorphisms gives the desired equality.
