# The compact-open topology on scalar holomorphic sections

`complexHolomorphicContinuousSections` realizes scalar holomorphic sections
as a subalgebra of continuous functions with the induced compact-open
topology. Holomorphic germs are continuous, so this realization preserves
the algebra of sections on every open.

On an open contained in a regular chart, `complexPointChartOn` identifies
the open with its coordinate image by a homeomorphism.
`complexHolomorphicSectionsChartEquiv` transports sections by
precomposition with the chart inverse. The chart germ criterion identifies
the transported functions with holomorphic functions in Euclidean
coordinates. The map and its inverse are continuous for the compact-open
topologies by continuity of precomposition.

On a chart open, the subalgebra is closed because it is the continuous
preimage of the closed subspace of holomorphic functions in coordinates.
For a smaller open whose compact closure lies in the larger open, the
coordinate image of that closure contains the closure of the coordinate
image of the smaller open. Coordinate restriction is therefore compact
by the scalar Montel theorem, and the coordinate equivalences transport
that compactness to the restriction between the section spaces.

These identifications give the scalar section spaces used in Cartan's
construction of compact restriction for coherent sheaves.
[Cartan, *Un théorème de finitude*, §3](https://www.numdam.org/item/SHC_1953-1954__6__A17_0/)
