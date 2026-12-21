# Compact conjugation on the integral faces of the cover

The cancellation argument in Waldspurger, §5.4, p. 155, uses a change of rational class that leaves the weighted orbital integral unchanged. This module derives the `PreservesTerms` hypothesis of `RamifiedCoverTransfer` from local actions on the faces and a condition on stabilizer measures.

A `PinnedAlignment.FaceAction` for an integral torus point consists of compatible group and Lie algebra automorphisms on the cell, an Iwasawa map on the covering face, reflection of membership in the level, preservation of the test lattice, and compatibility on the common Lie algebra with the differential into the ambient pinned group. Existence of these data is a hypothesis.

Given two classes related by the ambient action modulo the rational image, `correction` pulls the orbit relation back through the injective differential. The inverse of the resulting rational conjugator lifts through the common Levi isomorphism. Its image on the face carries the transformed representative to the second specified representative. In `motion` the face isomorphism identifies this correction with a point of the Levi used in the height. Thus the centered vertices agree by `CellHeightTransport`.

`preservesTerms_of_map` requires the resulting stabilizer isomorphism to push each source Haar measure to the target measure. `preservesTerms_of_standard` obtains this for rows with volume one on the largest compact subgroups. Both results concern the given family of quotient measures. Neither changes the measure of a class or chooses new representatives.
