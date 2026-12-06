# Stalks of a closed subscheme through an isomorphism of the ambient stalks

Module `Hironaka.Scheme.BlowUpSequence.ClosedImmersionStalk`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For a closed immersion `g : Y ↪ X`, `stalkEquivQuotient_of_isClosedImmersion` identifies the stalk on `Y` with the ambient stalk modulo the stalk of `ker g`, using surjectivity and the kernel formula for the stalk map. `isRegularLocalRing_stalk_of_isIso_stalkMap_of_stalkIdeal_eq` transfers regularity from a point of one closed subscheme to a corresponding point of another when the ambient stalks are isomorphic by the given map and the defining stalk ideals correspond by extension. The quotients are then isomorphic; neither an ambient scheme isomorphism nor equality of the subschemes globally is needed.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/BlowUpSequence/ClosedImmersionStalk.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
