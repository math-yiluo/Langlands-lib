# Verifying the dual torus action

`dualTorusAction` proves `DualTorusActionStatement`. Apply the Chevalley
character formula for the inverse torus map to the inverse coweight
equivalence. To identify the image of a cocharacter, write it in
Chevalley coordinates and pair against every character. Associativity of
composition moves the torus action to the character. The transpose
identity of the root datum automorphism then gives the expected weight,
by perfectness of the pairing.

The section formula is `dualTorusSections_precomp`. For a based
automorphism, `splitOuterAction_square` identifies the torus action in
the dual group. The weight map after exchanging roots and coroots is the
inverse of the coweight map, so the inverse in the square cancels it.

Finally apply the character formula of the pinned torus lift to the
inverse automorphism and its cocharacter formula to the original
automorphism. These give respectively pullback on weights and
postcomposition on coweights. Precomposition on complex dual points now
agrees with `TwistedTransferFactor.pullDual`.
