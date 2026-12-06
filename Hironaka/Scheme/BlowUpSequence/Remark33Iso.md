# Colon ideals along ring maps and open immersions; inequalities on covers

Module `Hironaka.Scheme.BlowUpSequence.Remark33Iso`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For rings, `Ideal.comap_colon_of_surjective` says that contraction along a surjective map commutes with colon of two ideals. The reverse membership implication lifts a test element of the denominator ideal through the surjection. `Ideal.map_colon_of_bijective` gives the direct-image identity under a bijection by lifting the elements tested and using injectivity.

The lemma `le_of_comap_le_of_iSup_eq_top` detects ideal-sheaf inclusion on a family of affine open immersions whose ranges cover the scheme. With affine source, `comap_colon_of_isOpenImmersion` identifies the restriction of a sheaf colon by an invertible ideal with the colon of the restrictions, using the coordinate ring isomorphism onto the affine image. The identity `specIdealSheaf_colon` likewise computes the sheaf colon on Spec R by the ring colon, provided the denominator ideal sheaf is invertible.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/BlowUpSequence/Remark33Iso.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
