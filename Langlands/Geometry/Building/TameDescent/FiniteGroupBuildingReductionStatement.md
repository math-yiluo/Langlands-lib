# Reduction of the theorem over the maximal unramified extension

`Langlands.Geometry.Building.FiniteGroupBuildingReductionStatement.{u}`
states the implication from `FiniteGroupBuildingExistenceStatement.{u}`
and `UnramifiedZeroPointsMapStatement.{u}` to
`FiniteGroupBuildingStatement.{u}`.

The first premise supplies the map with the fixed-point and apartment
properties of Kaletha–Prasad Theorem 12.7.1(1) in the reduced setting.
The second premise gives the subgroup inclusion needed for the
pointwise parahoric equality of part (3). The conclusion includes
uniqueness among maps with `IsFixedPointEmbedding`. Uniqueness uses
agreement at vertices and then agreement on their convex hulls in each
apartment. The pointwise parahoric equality uses equivariance and
injectivity to compare the two fixers.

The source is Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach*
(2023), Theorem 12.7.1, printed pp. 458–459 (PDF pp. 489–490), read with
the authors' corrections of 1 November 2024 (corrections PDF pp. 47–48).
The functoriality premise is derived from Lemma 11.5.1 and Proposition
11.5.4, printed pp. 430–431 (PDF pp. 461–462).
