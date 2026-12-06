# Charts and properness of the glued blow-up

Module `Hironaka.Scheme.BlowUp.Glue.Charts`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

Given Cartesian naturality for the affine blowup system, `blowUpOf.isOpenImmersion_ι` and `opensRange_ι` identify each glued component with the inverse image of its base open. The composite `blowUpOf.chart` of a ratio chart with that component is open, and `chart_π` gives the usual chart map over the affine base. These charts cover the inverse image of the open (`iSup_opensRange_chart`), and `chart_preimage_chart` computes the intersection on one chart as the basic open of the ratio of the other generator to its own. For a locally Noetherian base, `blowUpOf.isProper_π` is checked on the affine base opens using their Cartesian squares and finite generation of the local center ideals.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/BlowUp/Glue/Charts.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
