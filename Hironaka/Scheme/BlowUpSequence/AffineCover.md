# The finite affine cover of a scheme as one smooth surjection

Module `Hironaka.Scheme.BlowUpSequence.AffineCover`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For compact `X`, `finiteAffineCover` takes a finite subcover of the affine cover. The coproduct `affineCoverScheme X` is affine, and `affineCoverDesc` maps it onto `X` as a coproduct of open immersions. Smoothness of relative dimension zero and local finite type are checked on the summands. Surjectivity is the covering property.

`affineCoverPair` is the fiber product of this cover with itself over `X`; `affineCoverFst` and `affineCoverSnd` are smooth surjections by base change. When `X` is separated over a field, `isAffine_affineCoverPair` makes the pair affine as well, using the affine cover source and the separated structure morphism. The cover and overlap inherit the stated local finite-type properties over the field. Affineness of the overlap uses the separation hypothesis, unlike affineness of the finite coproduct itself.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/BlowUpSequence/AffineCover.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
