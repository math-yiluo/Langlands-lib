# Proper comparison for the cohomology of a Weil carrier

`compactCohomologyIsoOrdinaryPointGrade` applies the point grade functor to the
comparison of compact and ordinary pushforward of a bounded constructible
complex on a proper scheme. Its component on a complex is the graded image of
the underlying proper comparison morphism, as expressed in
`compactCohomologyIsoOrdinaryPointGrade_hom`.

`compactCohomologyIsoAdic` specializes to the degree-zero condensed carrier of
a Weil sheaf on the proper geometric fibre. It combines the proper comparison
with `gradedHomIsoLinearSections` and the inverse of
`adicSectionsSingleIsoPoint` in cohomology. This gives the compact cohomology
carrier comparison in Joint 5 of the
[λ-adic bridge note](../../notes/geometry/lambda-adic-weil-sheaf-bridge.md).
Its proper pushforward step uses
`boundedConstructibleLowerShriekIsoLowerStar_padicAlgCl` from `weil-conjectures`.
