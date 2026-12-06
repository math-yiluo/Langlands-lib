# The exceptional set of a morphism

Module `Hironaka.Scheme.BlowUp.ExceptionalSet`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`Scheme.Hom.exceptionalSet` consists of points with no open neighborhood on which the morphism restricts to an open immersion into the target. `exceptionalSet_eq_empty_iff` identifies emptiness with `IsLocalIso`. If the restriction over an open target `V` is an isomorphism, `notMem_exceptionalSet_of_isIso_restrict` uses its source inverse image as an open neighborhood, so no point over `V` is exceptional. For `π : B → X` an isomorphism away from the support of `I`, `exceptionalSet_subset_support_comap` places the exceptional set in the support of the extended ideal. Only this inclusion follows from the isomorphism off the center.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/BlowUp/ExceptionalSet.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
