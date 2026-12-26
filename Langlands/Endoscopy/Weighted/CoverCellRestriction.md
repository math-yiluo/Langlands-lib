# Restriction of a common adjoint action to the face preimage

This is a geometric step in the compact change of variables of
Waldspurger, *Le lemme fondamental pondéré pour l'endoscopie tordue*,
§5.4, p. 155, with the face preimages of §4.4. It supplies the
restriction used in `CoverCellMotion` for an action arising from a
common integral adjoint quotient.

Take an integral section of the adjoint quotient and assume its action
on the original group fixes the torus defining the common Levi
pointwise. Each face cocharacter factors through that torus. Thus its
centralizer is preserved as a subgroup functor. The action on the
cover commutes with projection, so `preserves_face` gives equality of
the two inverse images as subgroup functors, including on non-field
tests.

`exists_cell_iso` uses the representing property of the face preimage
and the specified isomorphism with the integral cocharacter's generic
Levi. `adjointRestriction` takes rational points and the differential
of this same isomorphism. Their compatibility with the ambient action
follows by applying the two functors to its inclusion square.

For standard stabilizer measures and a rational correction in the
common covering Levi relating two representatives after the action,
`adjointTransport` now gives the change of variables on each measured
term. The hypothesis on the correction is in the ambient covering Lie
algebra and is independent of the face.
