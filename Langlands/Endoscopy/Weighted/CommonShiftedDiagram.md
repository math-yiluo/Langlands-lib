# The character on the Levi of a surviving twist

This is the application of `ShiftedMatchedPinning` and `RationalCharacterDiagram` to the common representatives of `CommonRefinement`, for the passage from (5) to (6) of Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.4.

For each surviving twist, `CommonTwists.leviMap` composes the lower face inclusion with the corrected twist morphism. `smaller_apply` identifies its rational point map, followed by the Levi embedding, with the homomorphism used by the refinement. Consequently `Refined.intoLevi_eq` carries the inclusion into the subgroup back to the rational point map under `RationalLevi.equiv`.

`Refined.TorusData` specifies a placement, covering and matching on this morphism. `Parameters` requires the given Levi character and the character of the source extension to have the indicated parameters on the rational points of the Levi scheme. In particular, the first uses the ambient parameter of the endoscopic relation. These are parameter hypotheses, separate from the assertion about the Lie orbit weight.

Uniqueness in `TorusAbelianization.hasParameter_iff` identifies the first character with the evaluation of that parameter. `characters` transfers the geometric character diagram to the subgroup, and `source_parameter` transfers the second parameter. Finally `weight_eq` uses the pinned comparison and the inclusion identity to show that the weight for inverse transport is the pullback of the given Levi character. This last argument is independent of the extra order and root character conditions used to form a matched pinning.
