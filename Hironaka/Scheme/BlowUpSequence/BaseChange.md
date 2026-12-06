# Base change of a blow-up sequence along a field extension

Module `Hironaka.Scheme.BlowUpSequence.BaseChange`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For a field homomorphism `σ : k → L`, `flat_and_surjective_specMap` proves that the induced map of spectra is flat and surjective, by the faithfully flat extension of fields. Thus the projection in `Triple.IsBaseChangeOf` has both properties. At each index, `isPullback_pullbackStageHom` pastes the stage pullback square with the field-extension square so the new stage is the base change of the old one over the field.

`isSmooth_pullback` uses the Cartesian square for the closed center and smooth base change to show that a smooth sequence over `k` remains smooth over `L`. `noEmptyCenters_pullback` uses surjectivity on each stage and the support of the extended ideal to ensure that a nonempty center does not become empty. This is raw pullback of sequences, with the same number of steps.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/BlowUpSequence/BaseChange.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
