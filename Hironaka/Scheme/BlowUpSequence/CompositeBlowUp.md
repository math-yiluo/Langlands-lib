# A finite succession of monoidal transformations is one blow-up

Module `Hironaka.Scheme.BlowUpSequence.CompositeBlowUp`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For a blowup sequence on a Noetherian scheme, `exists_blowUp_composite_iso` produces a single ideal `K` on the base and an isomorphism `e : S.last ≅ K.blowUp` with `e.hom ≫ K.blowUpπ = S.composite`; `e.hom` is the only morphism over the base with this property. The support of `K` is the union of the images of all center supports under their stage maps. The empty sequence uses the unit ideal. In the inductive step the first blowup remains Noetherian, so the tail has a single center by induction; `blowUp.exists_comp_iso` (two blow-ups as one) combines the first center with that center and gives the support union (`exists_blowUp_composite_iso_cons`, `exists_blowUp_composite_iso_nil`). The result concerns the composite and does not identify a preferred center for the entire sequence.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/BlowUpSequence/CompositeBlowUp.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
