# Pushforward exchange of cone triangles on strict charts

`triangle_comp₃_hom₁`, `triangle_comp₃_hom₂` and `triangle_comp₃_hom₃` compute
a vertex of a composite of three morphisms of triangles from given formulas for
the outer two.

`strictChartConePullbackExchange` is `chartPullbackConeExchange` for the
specialization squares of a map of strict charts.

`strictChartConePushforwardExchange` is the mate of the pullback exchange of
the specialization cones, under the total-space adjunction and the
special-fibre adjunction on triangles. Its first vertex is the mate of the
special-fibre pullback comparison. Its second vertex is the mate of
`NearbyCyclesModel.Hom.pullbackExchange`, hence the nearby cycles
pushforward exchange in SGA 7 XIII (2.1.7.1).

`chosenChartPushforwardExchange` transfers this map to the chosen
vanishing-cycles triangles using their comparisons with the cone triangles.
The comparison on each of the first two vertices is the appropriate
identification used to define the functorial specialization cone.
`chosenChartPushforwardExchange_hom₃` writes the third vertex of the chosen
exchange as the third vertex of the cone exchange conjugated by the
identifications `FunctorialCone.thirdIso` of the chosen third vertices with the
cones. The proof
of `isVanishingCyclesProperExchange_chosenChartPushforwardExchange`
uses the formulas for those identifications and the fact that the right
mate commutes with the identification of the outside functors.
