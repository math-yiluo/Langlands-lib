# The induced metric on a building identified with fixed points

The metric clause of Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach*
(2023), Theorem 12.9.2, identifies the building over the base field with
the fixed points in the building over the extension. The construction
here gives the lower metric from a supplied invariant upper metric, as
in the metric comparison of Remark 12.7.2.

`ValuationBuildingData.MetricRealization.pullbackFixedPoints` induces the
upper metric along an injective map whose range is the common fixed set
of a family of isometries. This set is closed since it is an intersection
of equalizers of continuous maps. Its induced metric is therefore complete.
An NPC midpoint of two fixed points is fixed by all the isometries.
Indeed, its image under each isometry has the same two half-distances,
and the NPC midpoint inequality implies that such a point is unique.
The ambient midpoint inequality then gives the NPC inequality on the
lower building.

For an embedding equivariant along a continuous map of rational point
groups, the induced metric has an isometric group action. The orbit maps
are continuous by composition with the continuous map of groups and the
ambient orbit maps. In the case of scalar extension,
`KPBuildingAssignment.hasTameMetricComparison_of_fixedPoints` applies
this construction to each invariant upper realization. The formula for
distances is the defining equality of the induced metric.
