# Stalks of the local blow-up

Module `Hironaka.Scheme.Smooth.LocalBlowUpStalk`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For any cartesian square obtained by base change along Spec 𝒪 at x → X, `flat_of_isPullback_fromSpecStalk` and `isPreimmersion_of_isPullback_fromSpecStalk` give flatness and the preimmersion property of the base-changed map. The theorem `isIso_stalkMap_of_isPullback_fromSpecStalk` then makes its stalk maps isomorphisms. A preimmersion gives surjectivity on stalks, and a flat local homomorphism of local rings is faithfully flat and therefore injective. This is a stalkwise conclusion and does not require the base-changed map to be an open immersion.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/Smooth/LocalBlowUpStalk.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
