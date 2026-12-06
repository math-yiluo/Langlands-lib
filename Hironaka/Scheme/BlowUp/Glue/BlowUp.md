# The blow-up of a scheme along an ideal sheaf: charts

Module `Hironaka.Scheme.BlowUp.Glue.BlowUp`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`blowUp.ι I U` embeds the affine blowup along `I(U)` as the inverse image of the affine open `U` in the global blowup (`isPullback_ι`, `opensRange_ι`). `blowUp.chart I U a` then composes an affine ratio chart with this inclusion. Its projection to `U` is induced by the algebra map to the ratio algebra (`chart_π`); these charts cover the inverse image, and their pairwise overlap within this `U` is the basic open of `b/a` in the `a`-chart (`chart_preimage_chart`). All these results specialize the gluing construction to its canonical affine pullback squares. `blowUp.isProper_π` assumes the base is locally Noetherian.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/BlowUp/Glue/BlowUp.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
