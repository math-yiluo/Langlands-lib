# Naturality of complex étale base change on the scaled Harris CM tower

`cmHarrisScaledComplexSchemes` indexes the complex CM schemes by scaled
levels and torsion stages. `cmHarrisScaledComplexProjection` maps this diagram
to the geometric CM schemes. The maps of geometric schemes here are the
transporter maps, obtained by specializing the geometric Galois diagram to
the identity Galois arrow. The projections commute with these maps by
`cmHarrisComplexProjection_map`.

`cmHarrisScaledComplexCoefficientDiagram` pulls back the geometric coefficient
diagram along those projections. Each transition uses the inverse-image
identification of the corresponding commuting square and the inverse image of
the geometric coefficient transition. In particular it uses the original
scaled coefficient transport and the original torsion reduction.

`cmHarrisScaledComplexTorsionCohomologyIso` identifies the underlying geometric
torsion cohomology diagram with the cohomology of these complex coefficients.
The map on each vertex is the pullback underlying
`cmHarrisComplexTorsionCohomologyIso`, which is invertible by proper smooth
base change for the finite locally constant coefficient stages. Naturality
comes from `CoefficientDiagram.cohomologyPullbackNatTrans`, which applies
cohomological composition and coefficient naturality to every transition.
