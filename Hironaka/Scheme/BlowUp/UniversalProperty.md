# The universal property of the blow-up as a predicate

Module `Hironaka.Scheme.BlowUp.UniversalProperty`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`IsBlowUp I π` requires that `π : B → X` pull the ideal `I` back to an invertible ideal and that every `f : Y → X` with invertible inverse image of `I` factor uniquely through `π`. `IsBlowUp.exists_lift` and `IsBlowUp.hom_ext` extract existence and equality of two lifts over the same admissible morphism from unique factorization. `comap_comp_isInvertible_iff` rewrites admissibility for a composite by iterating inverse image. This is a characterization of blowup morphisms, independent of a presentation by affine Proj charts.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/BlowUp/UniversalProperty.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
