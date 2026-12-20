# The Lie algebra of the preimage of a Levi

For `V : LiePinnedCoverLevi M N`, the condition `V.IsFace ν` means that the cocharacter `ν` is dominant and its zero simple roots are exactly those selected by `V.simple`. A `V.Realization` gives a group map inducing the prescribed torus map after base change, with geometric image in the centralizer of such a cocharacter.

`LiePinnedCover.Face` specifies a cocharacter defining the chosen face of the ambient root system. Over the geometric field the closed subgroup of the semisimple cover is required to be the full preimage of the cocharacter centralizer. The range criterion for a composite then puts the image of the subgroup in the centralizer. With the torus square of `LiePinnedCover` this gives `Face.realization`.

`differential` is the tangent map over the ground field of the subgroup inclusion followed by the ambient central isogeny. The proof of `differential_injective` adapts the Lie centre argument of `DiagramLieCoverLie` to the semisimple ambient cover. In characteristic zero, a tangent vector killed by the isogeny is a central point over the dual numbers. Its adjoint differential vanishes, so it lies in the Lie centre and hence in the radical, which is zero. The inclusion already has injective differential since it is a closed immersion. Composing proves faithfulness even when the subgroup itself has a central torus.
