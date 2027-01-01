# From the matrix inclusion to the Weil realization

This module assembles the two centres, the inclusion and the section in
`ZPair.DualRealization`, using the dual-group description of
Kottwitz and Shelstad, *Foundations of twisted endoscopy*, §2.2, pp. 21–22.
It assumes `ZDual.MatrixInclusion` and a splitting section of the new model.
The inclusion data specify a closed embedding on matrices, generation by
the image and the centre, compatibility of the actions, and the embedding
on a compatible pair of maximal tori.

`kernelEquiv` identifies the kernel of the second projection with its
matrix subgroup by dropping the identity coordinate. The equivalence and
its inverse are continuous, and the kernel is closed if the second group
is \(T_1\). This gives closedness for the inclusion into the full Weil
pullback by composition.

`characterInclusion` uses the coordinates of `CentreCoordinates.ofCharacter`
to map characters of the algebraic fundamental group into the dual group.
`isInducing_centreEval` identifies the topology with the topology of
pointwise evaluation. The centre is closed by the closedness of the dual
model and of the centralizer. `centreEval_action` gives the contragredient
Galois action after evaluating at the inverse translate of a cocharacter.

To prove compatibility of the two centres, `characterInclusion_atChoice`
transports the character to a second torus using the canonical comparison
of fundamental groups. The conjugation in the comparison of the matrix
embeddings fixes the central matrix. The new torus is the one presenting
the fundamental group of the z-extension. Thus `characterInclusion_map`
can use the defining formula of `algebraicFundamentalGroupMap` on this
torus, followed by comparison on the old group, to identify the two images.

Finally `realization` takes the given matrix embedding into the Weil
pullback over the identity. Generation follows by writing the central
factor using the surjectivity of the centre coordinates. The section is
the pullback of the given splitting along the Weil projection.
`realization_galois`, `realization_torus` and `realization_lift` give the
action on the centre, the torus coordinates of the inclusion and the
pointwise conjugation law. The last step uses `datum_lift` to convert
the compatible Galois lift to an element of the datum.
