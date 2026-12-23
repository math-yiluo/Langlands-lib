# Orbits above the chosen ordinary representative

The passage from (5) to (6) in §5.4 of Waldspurger's *À propos du
lemme fondamental pondéré tordu*, pp. 154–155, refines each ordinary
rational orbit by the image of the covering group. An ordinary
representative may have been fixed before recovering the shift. Its
index type depends on that representative.

`Projection.refinementAt` takes the equality of the shifted base point
with this fixed representative. It uses the equality in the proof that
`lieClassPoint` gives orbit representatives. The underlying points and
indices are those of the fixed representative, so no transport of
indices is required when reading the covering points. `presentationAt`
uses the identity coordinates and the left inverse of the shift.

`Indices` is the dependent sum of the ordinary classes and their
refinements. `point` uses the same inverse transporter as
`scOrbitPoint`, independently of the embedding in the ambient group.
`shift_pointAt` proves the corresponding formula downstairs by
substituting the base point and applying `shift_point` with the identity
embedding.

`image_eq` follows from the bijection on the shifted locus and the left
inverse. For `cover_reps`, apply `SCRefinement.representatives` with
the identity equivalence of the covering group and the identity
embedding of its Lie algebra. The restriction property identifies the
action through the image with the covering group's adjoint action.
Replacing the projection image by `image_eq` gives representatives of
all rational orbits in the specified geometric orbit.
