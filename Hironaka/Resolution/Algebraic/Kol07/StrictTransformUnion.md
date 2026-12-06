# Strict transforms of finite unions, monotonicity, reducedness

Module `Hironaka.Resolution.Algebraic.Kol07.StrictTransformUnion`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

On a locally Noetherian scheme, `coe_support_strictTransform_biUnion` identifies the support of the strict transform of an ideal J with the finite union of the strict-transform supports of any ideals whose supports cover V(J) exactly. The proof writes each support as a closure of the inverse image off the center and uses preservation of finite unions by closure. `coe_support_strictTransformSeq_biUnion` iterates this identity for every stage.

`strictTransform_mono` and `strictTransformSeq_mono` give monotonicity for ideal inclusion, using pullback and saturation. `isReduced_strictTransformSeq_subscheme` preserves reducedness of the subscheme under iteration. The finite-union identity itself is set-theoretic; it does not assert an equality of ideals.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Kol07/StrictTransformUnion.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
