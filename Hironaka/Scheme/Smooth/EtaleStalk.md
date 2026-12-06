# Stalks of a scheme étale over a field are fields

Module `Hironaka.Scheme.Smooth.EtaleStalk`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For a morphism to Spec k smooth of relative dimension zero, `isField_stalk_of_smoothOfRelativeDimension_zero` makes each source stalk a field. Relative dimension zero makes the map étale, so its essentially finite type local ring map is formally unramified. Its target maximal ideal is the extension of the source maximal ideal, which is zero because the stalk of Spec k is k. A local ring with zero maximal ideal is a field.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/Smooth/EtaleStalk.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
