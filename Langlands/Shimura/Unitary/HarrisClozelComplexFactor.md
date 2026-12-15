# Complex factors of the cuspidal Hilbert completion

`complexPlaceCoordinate` includes a single complex factor in the general
linear group over the infinite adeles. It uses `complexMatrixChart`,
entrywise conjugation if the orientation is `true`, and the inverse of
`archimedeanGLCoordinates` after the single-place inclusion.

For a regular conjugate self-dual cuspidal realization with the specified
infinitesimal character and determinant-band inner product,
`exists_complexFactor` produces an irreducible unitary complex group
representation for this coordinate. It has the infinitesimal character
of the base-change weight for `complexCoefficientAt` and embeds isometrically
in the given adelic Hilbert completion, intertwining the coordinate action.

## Origin and proof

Use `exists_complexPlaceComponent` to choose an irreducible admissible
algebraic place subspace. `cuspidalHilbertPlaceRealization` realizes it
on the closure of its image in the completion. Apply `complexRealization`
to this restricted action. The inverse of `complexRealizationEquiv`,
followed by inclusion of the algebraic subspace, gives a Lie-equivariant
injection of the compact-finite vectors by `complexRealizationEquiv_lie`.
On the Hilbert space the embedding is the isometric inclusion of the
closure itself. Finally `orientedComplexRep_character` computes the weight,
and `orientedComplexEquiv_action` transports the embedding into the desired
coordinate.
