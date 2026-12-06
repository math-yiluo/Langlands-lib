# The projective bundles over the affine opens

Module `Hironaka.Scheme.ProjectiveBundle.Functor.Defs`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For a quasi-coherent module sheaf F on X, `projectiveBundleFunctor` assigns to each affine open U the Proj of the symmetric algebra of Γ(F,U) over Γ(X,U). For U ⊆ V the ring and module restriction maps induce the morphism from the bundle over U to the bundle over V, since restriction has spanning image after allowing scalars on U. The identity and composition laws follow from those of affine Proj maps and the presheaf restrictions.

The natural transformation `projectiveBundleNatTrans` has components the affine bundle projections followed by the canonical identifications of the section spectra with the affine opens. Naturality uses the affine structure-map identity and compatibility of the affine identifications with restrictions.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/ProjectiveBundle/Functor/Defs.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
