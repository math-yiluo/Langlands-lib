# Measured changes of class at a common twist

In the compact change of variables of Waldspurger, *Le lemme fondamental
pondéré pour l'endoscopie tordue*, §5.4, p. 155, the group in which
one moves the class can depend on the twist. This module connects the
pinned action to the measured face terms of §4.4, pp. 144–147.

`CoverMap.AdjointModel` requires a common integral adjoint quotient for
the cover of the chosen twist and its target, and equality of the two
maps from the common covering Levi into that target. The pinned cover
has its own ambient group. Only the composites out of the Levi are
compared. The construction below also uses a pinned face and standard
measures on the given row.

* `Face.through_levi` lifts the pinned torus along the central isogeny.
  After extension of scalars its image commutes with the face
  cocharacter, so the preimage description of the Levi and faithfully
  flat descent give a factorization through the Levi over the base.
  `AdjointModel.lift` transports this factorization across the square
  to the torus lift used for the action on the original group.
* The integral adjoint quotient gives an isogeny on the generic fibre.
  Differentiating the square identifies its effect on representatives
  with the pinned differential. `correction` writes the orbit member
  supplied by the pinned action using a rational Levi point. Injectivity
  of the isogeny differential on the semisimple cover gives the equality
  upstairs, where the inverse Levi point corrects the representative.
* `changes` uses the torus lift to see that an integral torus section
  fixes the torus defining the common Levi. `adjointTransport` then
  restricts its action to the face and applies the rational correction,
  with measure and height compatibility. This gives `PinnedChanges` for
  the given row.

The square, integral quotient, pinned face, regularity of the images and
standardness of the row are inputs to this argument.
