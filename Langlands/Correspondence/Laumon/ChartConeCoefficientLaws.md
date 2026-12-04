# Compatibility laws for the coefficient comparisons of strict-chart cones

`chartConeSystem_isCoefficientCompatible` proves the four coefficient compatibility clauses
for the specialization cone system of a strict chart. Its Galois action follows the
geometric pullback exchange with the inverse of the pullback composition isomorphism
along the chart projection.

`ChartConeCoefficients` gives the morphism of triangles and naturality in the complex on the
chart. For arithmetic compatibility, `specializationConeCoefficient_along_projection` combines
the mixed exchange law on the third vertex with naturality, for a projection fixed by the
automorphism on the total scheme. The projection square follows by inverting the composition
isomorphisms in `derivedUpperStarExtendScalarsIso_hom_app_compOfEq`.
`chartConeCoefficient_action` applies this law to the strict-chart projection.
`chartConeCoefficient_comp` applies the transitivity of the derived scalar extension
exchange to the specialization cone of the chart.
