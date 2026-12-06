# The projective bundles over the affine opens glue

Module `Hironaka.Scheme.ProjectiveBundle.Equifibered`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For a quasi-coherent sheaf of modules F, `projectiveBundleNatTrans_equifibered` makes every transition square of the affine projective bundles cartesian. For U ⊆ V affine, restriction generates the module on U and satisfies the scalar-extension property. These two facts supply the spanning and extension hypotheses of the affine projective bundle base-change theorem. Pasting with the canonical identifications Spec Γ(X,U) ≅ U and Spec Γ(X,V) ≅ V gives the square over the open inclusion.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/ProjectiveBundle/Equifibered.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
