# Sections of a quasi-coherent sheaf over affine opens

Module `Hironaka.Scheme.Modules.Sections`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For U ⊆ V open, `resₗ` views the restriction of sections of F as linear over Γ(X,V), with the target scalars restricted along Γ(X,V) → Γ(X,U). For affine V, `topSectionsEquiv` identifies Γ(F,V) with global sections of the restriction to Spec Γ(X,V); `isLocalizedModule_restrict_fromSpec_iff` compares the corresponding localization statements under this identification.

If F is quasi-coherent and V is affine, `isLocalizedModule_resₗ_basicOpen` identifies the module on D(r) with the localization of Γ(F,V) at r. For any two affine opens U ⊆ V, `isBaseChange_resₗ` gives the stronger restriction formula as scalar extension from Γ(X,V) to Γ(X,U). The proof checks the canonical tensor map after localization on basic opens of V contained in U, which cover U. Thus the images of sections over V span the module over U (`span_range_restrictionMap_eq_top`), and `exists_extend_restrictionMap` extends a semilinear map out of Γ(F,V) into a Γ(X,U)-module to a linear map on Γ(F,U). The affine inclusion is not required to be a single basic open.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/Modules/Sections.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
