# Regular systems of parameters and simple normal crossings under a field extension

Module `Hironaka.Scheme.BlowUpSequence.BaseChangeParameters`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`Algebra.FormallySmooth.of_charZero` proves formal smoothness of a characteristic-zero field extension using a transcendence basis and the separable algebraic extension over the resulting rational function field. Base change to an affine open and localization give `formallySmooth_stalkMap_of_isPullback_specMap` for the projection. This works without a finite-type hypothesis on the extension itself.

Here `p` is the projection of a cartesian square over `Spec σ` for a field map `σ : k →+* L`, and every result assumes `k` of characteristic zero. When `X` is moreover smooth over `k`, `exists_isRegularSystemOfParameters_stalkMap_of_isPullback_specMap` extends the images of a regular parameter system to one upstairs. `exists_isSncAt_comap_of_isPullback_specMap` reuses the same parameters for the pulled-back boundary members through the injective parameter index map. This gives `isSnc_comap_of_isPullback_specMap`, checking regularity of the divisor stalk quotients, and `hasSncWith_comap_of_isPullback_specMap` transports the coordinate condition on a center as well.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/BlowUpSequence/BaseChangeParameters.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
