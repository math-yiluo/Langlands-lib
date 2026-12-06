# The first-centre index along pushforwards and isomorphisms

Module `Hironaka.Resolution.Algebraic.Kol07.Thm36.IndexTransport`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For a closed immersion j, `strictTransform_map` compares strict transform of a pushed ideal on the ambient blow-up with the pushforward of the strict transform on the smaller blow-up. `strictTransformSeq_pushforward` iterates this equality along the lifted stage immersions. Since ideal images along a closed immersion reflect inclusion, `centerContains_pushforward_iff` and `firstCenterIndex_pushforward` preserve the containing predicate and its least index. `centerContains_pullback_iff_of_isIso` and `firstCenterIndex_pullback_of_isIso` give the analogous comparisons for pullback under an isomorphism. The default index is preserved because lengths are unchanged.

For characteristic-zero triples, `BR_affine_comp_eq_of_BP_eq_pushforward` and `BR_affine_eq_of_BP_eq_pullback` compare the affine resolutions when the input ideal and principalization sequence already correspond under the closed immersion or isomorphism. The stopping index is unchanged, and truncation commutes with the indicated operation. These statements take compatibility of ambient principalization as a hypothesis.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Kol07/Thm36/IndexTransport.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
