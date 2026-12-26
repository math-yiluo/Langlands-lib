# Matched pinnings from shifted torus data

This construction specializes the comparison of coefficients in Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.4 to a single pinned Lie chart shared by the two sides. It is derived from `ShiftedPinnedCharacter` and the definitions of `CoveringLevi.MatchedPinning` and `CoveringLevi.PinnedLieTarget.CharacterTransport`.

`RootConditions` records the requirements on the residue characteristic, the order killing the semisimple point, and the chosen root characters. `matchedRoots` uses the transfer roots of the Lie chart itself. The required compatibility of the Galois action with restricted roots follows from the chart's `DiagramLieGalois` data.

`Matching` combines a geometric covering square and compatible ambient coordinates with a twisted torus, a pinning with conjugation, a Weil torus, a parameter satisfying the endoscopic relation, and coefficients with a phase compatible with inflation on the given splitting field. These data and the root conditions are hypotheses of the construction.

`Matching.pinning` uses the pinned Lie splitting and its original character. Regularity of the relative cocycle follows by multiplying the locally constant representative of the pinning by the image of the inverse splitting cocycle. `characters` is the character diagram of `ShiftedPinnedCharacter` in these coordinates.

`transport` acts by the identity on the group and Lie space. `characterTransport` uses the identity torus morphism. On cocycle representatives its change of coefficients leaves each class unchanged. Thus `pairing_kernel` applies directly, and evaluation on cocharacters reduces to `AmbientCoordinates.projected` and the pinned parameter formula `dual_apply`.
