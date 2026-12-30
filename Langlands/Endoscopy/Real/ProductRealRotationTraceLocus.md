# The measurable regular elliptic chart locus

Fix a real rotation model with continuous isomorphism and inverse and a complex chart for its distinguished real chart. `regularLocus` consists of the elements of the connected group whose images under `negativeCoset` can be realized by twisted compact rotations with pairwise distinct complex eigenvalues. The realizing chart can have any plane signs. `measurableSet_regularLocus` proves Borel measurability on the connected group. This gives a region for the two restricted integrals of `existsUnique_cosetDensity_region_iff`. There is no assertion of full measure or of the character formula on this region.

## Proof

* `simpleCoordinates` is open. Each eigenvalue is a constant, a circle coordinate or its inverse. Finitely many inequalities between continuous functions suffice.
* Fix the plane signs. If a real chart exists, `realEllipticComplexification` supplies a complex chart. For two such charts `ComplexChart.transport_twisted_real` descends the complex identity `transition_twisted` by uniqueness of real extension. It follows that `regularChartSet` is the range of conjugation of the simple twisted rotations of one chart by the full orthogonal group. In the reverse inclusion one conjugates the chart itself. If the signs admit no chart the set is empty.
* The open subset of the compact second countable torus is locally compact and second countable, hence σ-compact. In the rotation model the full group is homeomorphic to the product of the connected group with the two-element group, so it is Hausdorff and σ-compact. The continuous ranges for the individual signs have σ-compact union. Write the union as a countable union of compact sets. Their preimages under the continuous negative coset parametrization are closed.

This construction is derived from the real chart transport and complexification results and the semidirect product description of the full group. It does not require a measurable parametrization of the realizing charts.
