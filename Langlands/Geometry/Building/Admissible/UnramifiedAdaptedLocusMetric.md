# Closedness and segment containment of the adapted locus

This module proves KP Lemma 14.5.6 over `K = inertiaFixedField F`. For a fixed
source point, the locus of target points forming an adapted pair with it is
closed and contains the geodesics between its points. The target building
carries a metric satisfying `IsEnlargedRootMetric` and is nonpositively curved.

## Enlarged displacements

`IntegerValuationBuildingData.enlargedTranslation_surjective` shows that every
displacement of the enlarged apartment is the image of a real cocharacter of the
maximal split torus. It assumes integer-valued building data and a split
component `aG`. The proof lifts the reduced displacement and then corrects its
central coordinate by a cocharacter of the split component. Character
restriction to the split component identifies those cocharacters with the
central factor.

## Adapted charts as equalizers

`IntegerValuationBuildingData.closed_geodesic_adaptedChart_of_translate`
fixes a source chart `g · x₀`. It assumes that the split-torus locus of
`f(g S g⁻¹)` is closed and contains geodesics. It also assumes cocharacter
translations on that locus that are isometries and can be computed in every
chart containing the torus. On this locus the adapted-chart conditions are
equalities between pairs of isometries: cocharacter translations and their
composites with rational-point actions. The normalizer-orbit condition of an
adapted chart follows from normalizer equivariance. The proof applies
equivariance at the zero direction and uses the surjectivity above to choose
a direction for the normalizer displacement.

The equalizers are closed in the torus locus by continuity, hence closed in
the building. Take a geodesic joining two points of an equalizer. At each
parameter the two image points have the same distances to the endpoint images
and satisfy the segment distance equality. Nonpositive curvature makes them
equal.

## The loci over the maximal unramified field

`MaximalUnramified.BuildingData.closed_geodesic_enlargedTorusLocus` shows that
the locus of apartments whose tori contain a given split torus is closed and
contains geodesics. This locus is the common fixed set of the bounded rational
points of the torus (`mem_enlargedTorusLocus_iff_fixed`). These points act by
isometries. A point on a geodesic is determined by its distances from both
endpoints.

`MaximalUnramified.BuildingData.closed_geodesic_adaptedPair` writes the adapted
locus of a source point as an intersection. It intersects the split-torus locus
of the image of the split component with the adapted-chart loci for all source
charts through the point. The torus translations
`enlargedTorusTranslate` satisfy the hypotheses of
`closed_geodesic_adaptedChart_of_translate`. The intersection is closed and
contains geodesics.

## Source

This is the closedness and segment-containment argument of
Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
`kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`,
Lemma 14.5.6, printed pp. 501–502 (PDF pp. 532–533), with the
translation directions of §4.3.4. The proof uses equalities in the
enlarged building and the uniqueness of geodesic points by their
endpoint distances.

Surjectivity of `enlargedTranslation` is proved in [Enlarged apartment coordinates](ClosestPoint/Coordinates.md).
