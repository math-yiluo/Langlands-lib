# Point transport when the split tori match

`MaximalUnramified.BuildingData.apartmentComparison_eq_of_automorphismMapsPoint`
identifies the affine comparison under a torus-matching automorphism with
the point in `AutomorphismMapsPoint`. The definition of that relation uses
an inner automorphism to match the tori and uses the same group element
to translate the target point.

The proof uses the equivariance and affine-root transport of the canonical
building comparison to make it a chart isomorphism. It composes this
isomorphism with translation by the inner element and invokes
`MaximalUnramified.isChartIso_eq_buildingComparison` for the composite
automorphism. The point equation then has a common translation on both
sides. Canceling it and applying injectivity of the apartment map gives
the desired equality of apartment points.

This lemma relates the point relation used in the formulation of
Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023), §13.5,
Theorem 13.5.1(2), to the affine comparison used for the root and torus
restrictions, using the Library's chart comparison for the Bruhat–Tits
building.
