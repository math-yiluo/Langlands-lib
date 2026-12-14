# Local split levels from compatibility on adeles

For a chart at a rational prime $q$, `chartSplitLevel` is the subgroup of the local division group at a CM place $w$ over $q$ carried by the chart to the integral general linear group. `mem_divisionRationalChartLevel_iff_split` identifies membership in the rational chart level with simultaneous membership at all these places.

Suppose a family of subgroups over the CM field satisfies `HasCompatibleDivisionLevels` with `divisionGoodLevels` outside a finite set of rational primes. Then `IsTraceChart.splitLevel_eq` identifies each subgroup over a prime outside that set with `chartSplitLevel` for every trace chart at the prime.

## Origin and proof

The local comparison follows from the definition of `divisionChartOrder` and the decomposition `PlaceTensor.placeUnitsEquiv` applied to the unit and its inverse. The identity `primeDivisionFactor_tower` from `HarrisClozelPrimeCoordinates` and `finiteDivisionFactors_atPlace` from `HarrisClozelFiniteCoordinates` identify the components of a rational block with adelic evaluations. For a trace chart, the comparison therefore tests membership in the good rational level. Insert a single local group element at $w$ and the identity elsewhere. Both the chart comparison and adelic compatibility reduce to membership at $w$, which gives the subgroup equality.
