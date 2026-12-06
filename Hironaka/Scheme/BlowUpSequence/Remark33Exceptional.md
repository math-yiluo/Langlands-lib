# Covers by open immersions, and blow-ups of restrictions to opens

Module `Hironaka.Scheme.BlowUpSequence.Remark33Exceptional`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

The inequality lemma `le_of_comap_le_of_forall_exists` detects ideal-sheaf inclusion on a jointly surjective family of open immersions, by refining each source by affine opens. The identity `comap_colon_of_isOpenImmersion'` shows that inverse image along any open immersion commutes with the colon `hironakaColon` by an ideal sheaf K satisfying `HironakaIsInvertible` (this library's notion): the case of an open immersion with affine source, `comap_colon_of_isOpenImmersion`, is applied on each affine open of the source, and the two inclusions follow from the previous lemma.

For an open immersion h : Y → X, `isOpenImmersion_blowUpMap` shows that the induced map `blowUpMap h D` between blow-ups is an open immersion, being the base change of h along the blow-up map of X. If x on the ambient blow-up projects to h(y), `exists_blowUpMap_eq` lifts x to the pulled-back blow-up using the point-lifting property of the cartesian square of schemes. The lemma `specIdealSheaf_top` identifies the sheaf of the unit ideal on an affine spectrum with the unit ideal sheaf.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/BlowUpSequence/Remark33Exceptional.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
