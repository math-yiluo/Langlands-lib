# Point-count Hecke evaluation in conjugate-place frames

The generic comparison of coefficient sheaves applies the inverse-image
comparison for the inclusion into the conjugate trait and then uses the
associated-sheaf isomorphism for the change of model. It is an isomorphism
because the coefficient cover is a finite geometric torsor.

`cmHarrisPointCountHeckeConjugateGenericCoefficient` expresses the point-count
coefficient on the inverse images from the conjugate trait. The composite
pullback evaluation identity identifies a frame on the conjugate cover with
its image on the point-count cover. For frames with the first coordinates of
the fine-level chart, the point-count calculation then gives the scaled
lattice map in the conjugate frames.

`cmHarrisPointCountHeckeConjugateFrameCoordinate` composes the lifted frame
with the two first projections to the point-count trait cover. The section
evaluation theorem uses this coordinate for each leg.
