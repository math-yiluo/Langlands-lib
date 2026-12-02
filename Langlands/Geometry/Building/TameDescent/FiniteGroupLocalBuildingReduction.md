# Reduction of the local-field fixed-point theorem to apartment descent

`FiniteGroupLocalBuildingReductionStatement` states that the fixed-point theorem over the
maximal unramified extension, the extension of the finite-group action, and
`FixedPointApartmentDescentStatement` imply `FiniteGroupLocalBuildingStatement`.
The apartment-descent premise specifies the passage from the upper affine chart formula
to the lower formula for the same map. It assumes the upper apartment comparisons and the
ambient group's unramified model comparison.

`finiteGroupLocalBuildingReduction` unpacks the two unramified descent data. Base change
preserves the fixed-point representation on all test schemes and the open immersion of
the given reductive subgroup. The upper coefficient action is a chart isomorphism, so the
extension theorem gives the compatible finite-group action over the unramified extension.
The upper fixed-point theorem then gives the map between the upper buildings.

Conjugating the upper map by a coefficient automorphism preserves the fixed image, group
equivariance, and affineness on translated charts. The rigidity in
`MaximalUnramified.IsFixedPointEmbedding.eq_of_affineCharts` gives coefficient equivariance.
The map restricts to the coefficient-fixed loci, where its injectivity and finite-group fixed
image follow from `exists_fixedLocusLift`. Scalar extension on rational points is natural,
so the restriction is equivariant. The apartment-descent premise supplies its lower chart
formula.

The fixed-locus argument follows Prasad–Yu, *On finite group actions on reductive groups and
buildings*, Theorem 1.9 and §1.9.3, printed pp. 555–557. The upper theorem used here is
Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023), Theorem 12.7.1, read with the
corrections of 1 November 2024. The abstract apartment-descent premise isolates the affine
chart conclusion of the lemma in Prasad–Yu §1.9.3 in the supplied building data of KP
Axiom 4.1.27.
