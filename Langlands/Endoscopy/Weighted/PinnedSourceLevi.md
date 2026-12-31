# The lower Levi in the source frame

For an exponential position, `SourcePlacement.lowerIso` realizes the inverse of the shift's cocharacter identification as an isomorphism from the pinned torus of the lower Levi to the barred pinned torus over the separable closure. Its composite with `barredIso` specifies a map to the fixed torus of the matching frame.

`SourcePlacement.LeviTorus` asks for an element of the geometric connected centralizer carrying the lower torus inclusion to the frame inclusion **with this particular map of tori**. Conjugacy of the two torus images alone would leave the induced identification undetermined.

`lowerMap` uses the lower group isomorphism, the Levi and parabolic inclusions, and conjugation by the chosen element. Its underlying map is mono since both inclusions are closed. `fixedLevi` composes this map with the fixed subgroup inclusion and the frame conjugator. The torus square follows by composing the prescribed equality with `SourcePlacement.square`. The cocharacter equation follows from `lowerIso_coord` and `barredIso_coord`.

Given a lift of the original action, the twisted support statement and agreement of the quotient characters, `signedLevi` applies `FixedLevi.signed` to the root identified by `DiagramShiftData.index`. The shift's root equation gives the ambient Levi index, and the source placement evaluates the norm character. This construction derives the witnesses directly from the lower Levi and assumes no extension of the torus identification to an isomorphism of the full groups.
