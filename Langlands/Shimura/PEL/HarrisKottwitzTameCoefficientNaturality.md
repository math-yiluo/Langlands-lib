# Naturality of the full Harris coefficient model comparison

Fix a small tame level with hyperspecial level at \(p\) and a coefficient
place away from \(p\). Given integral representability, finite étale level
maps and the generic-fibre comparison data over the smooth trait,
`cmIntegralTraitFullTameCoefficientSystem` associates the full torsion module
diagram to the full tame cover tower. Its transitions combine the cover
projections with reduction of the coefficients.

Under the division hypothesis `D.IsDivision` and the supplied integral
properness statement `IntegralDivisionProperStatement`,
`cmIntegralTraitTameCoefficientSystemIso` identifies the chosen integral
model `cmIntegralTraitCoefficientModel` with this explicit system. On the
generic fibre, `HarrisKottwitzTameCoefficientGenericCovers` gives a
natural transformation after restriction of the deck actions. Its
components agree with the generic stage comparisons of
`HarrisKottwitzTameCoefficientModelComparison` followed by the change-of-group
isomorphisms. The component identity follows from the same square of cover
maps on the inclusion into the sheaves of sections on the covers.
Naturality on the trait follows from injectivity of generic restriction on
maps into the finite locally constant coefficient sheaves.
`cmIntegralTraitTameCoefficientSystemIso_hom_app` identifies the components
with the characterized integral stage maps.
