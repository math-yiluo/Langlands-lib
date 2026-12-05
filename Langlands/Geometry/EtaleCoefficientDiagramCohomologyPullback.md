# Cohomological pullback of geometric coefficient diagrams

In a commuting square of schemes, inverse image identifies the sheaves
obtained by either composite. If the upper coefficient map is the pullback
of the lower one through this identification, the ordinary small étale
cohomology maps commute with the vertical pullbacks.

`cohomologyPullbackWithCoefficients_square` rewrites the two successive
pullbacks using `cohomologyPullback_comp` and the corresponding
composition isomorphisms of inverse images. Naturality in the lower
coefficient morphism moves it through the vertical pullback. The remaining
inverse-image compositions cancel by the definition of `squareInverseImageMap`.

`CoefficientDiagram.cohomologyPullbackNatTrans` applies the square to every
arrow of a contravariant scheme diagram. Its target uses `CoefficientDiagram.pullback`,
whose transition maps use exactly the square comparison from the proof.
The construction is derived from these Library functoriality results.
