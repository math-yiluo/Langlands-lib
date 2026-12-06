# The blow-up of a smooth center in a smooth scheme is smooth

Module `Hironaka.Scheme.Smooth.BlowUpSmooth`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

Off the center, `smoothOfRelativeDimension_restrict_compl_support` gives smoothness of relative dimension n of the blow-up over the field because its projection restricts to an isomorphism. On a neighborhood given by adapted étale coordinates, `smoothOfRelativeDimension_restrict_of_etaleCoordinates` transports the local smoothness result to the restriction of the global blow-up using open base change.

Over a perfect field, let X be smooth of dimension n and the center smooth of dimension n−r, with r ≤ n. Theorem `smoothOfRelativeDimension_blowUpπ_comp` gives smoothness of relative dimension n of the blow-up over the field, and `smooth_blowUpπ_comp` its smoothness [Kol07, Notation 19]. The Jacobson property shows that the complement of the center together with coordinate neighborhoods covering its closed points covers X: a nonempty closed complement would contain a closed point. Pulling back this cover and using source locality of smoothness of fixed relative dimension proves the result. It concerns the composite to the field, not smoothness of the blow-up projection to X.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/Smooth/BlowUpSmooth.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
