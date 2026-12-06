# Torsion limits and scalar extension on the scaled Harris CM tower

`cmHarrisScaledTopologicalAdicCohomology` takes the inverse limit of
the ordinary torsion cohomology at each scaled level. Its arrows
are the maps of these limits induced by the scaled transporter maps.
Under the Artin unit and acyclicity assumptions,
`cmHarrisScaledTopologicalAdicCohomologyIso` compares this functor with
the forgetful image of geometric adic cohomology. The comparison uses
preservation of limits by the forgetful functor on Galois actions.

`cmHarrisScaledTopologicalLambdaCohomology` then extends scalars to the
chosen coefficient completion. The algebra tensor comparison identifies
extension of the underlying modules with the underlying modules of the
extended Galois actions. The proof checks its naturality on pure tensors.
Together these identifications give
`cmHarrisScaledTopologicalLambdaCohomologyIso` on the full scaled level
category.
