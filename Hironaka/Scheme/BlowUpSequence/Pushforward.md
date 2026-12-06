# Push-forward of a blow-up sequence from a closed subscheme

Module `Hironaka.Scheme.BlowUpSequence.Pushforward`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For a closed immersion j : Y → X, the push-forward j_*B of a blow-up sequence B on Y starts with X and has the same length (`length_pushforward`). The stage maps `pushforwardStageHom`, built recursively starting with j, are closed immersions lying over j. `center_pushforward` identifies the i-th center of j_*B with the image of the i-th center of B under the i-th stage map, and `ker_pushforwardStageHom` identifies the ideal of that stage map with the i-th strict transform of the ideal of Y under j_*B. The proofs iterate the one-step closed immersion `pushforwardBlowUp` and its kernel formula. `IsSmooth.pushforward`: if B is smooth over k via j ≫ f, then j_*B is smooth via f.

`pullback_pushforward` gives j*(j_*B) = B for every such j, so the push-forward is injective (`pushforward_injective`). `pushforward_pullback_of_strictTransformSeq_le` gives j_*(j*B) = B for a sequence B on X when every center is contained scheme-theoretically in the corresponding strict transform of Y, that is, the strict-transform ideal is contained in the center ideal; `strictTransformSeq_le_center_pushforward` shows push-forwards satisfy this. Both proofs are inductions using the inverse-image/image identities for ideals under a closed immersion.

For a cartesian square j' ≫ h = hS ≫ j with j, j' closed immersions and h flat, `pullback_pushforward_of_isPullback_of_flat` proves h*(j_*B) = j'_*(hS*B); `pullback_pushforward_of_isPullback` is the case of smooth h. The first centers agree by flat base change of ideal images, and the induced square of blow-ups is again cartesian, so the argument repeats on the tails. `pushforward_comp` gives functoriality for composable closed immersions, by the universal property of the blow-up. Finally, `seq_eq_pushforward_of_cover` descends an equality B(X') = j'_*B(Y') to B(X) = j_*B(Y) for a marked-sequence assignment commuting with smooth surjections, given a cartesian square with g : X' → X and hS : Y' → Y smooth and surjective and triples carrying the pullback data: both sides pull back along g to the same sequence, and pullback along a flat surjection is injective.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/BlowUpSequence/Pushforward.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
