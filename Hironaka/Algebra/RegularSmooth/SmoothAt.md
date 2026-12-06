# Smoothness at a point and its affine-local form

Module `Hironaka.Algebra.RegularSmooth.SmoothAt`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For a locally finitely presented morphism f : X → Y, `Scheme.Hom.mem_smoothLocus_iff_exists_smooth` says that membership of x in the smooth locus is equivalent to smoothness on some open neighborhood of x. The forward direction spreads formal smoothness of the stalk map to an affine neighborhood; the reverse uses compatibility of the smooth locus with restriction.

For f : X → Spec k, `Scheme.Hom.sectionsAlgebra` gives Γ(X,U) its k-algebra structure through pullback from global sections on Spec k. For U affine, local finite type implies this algebra is finite type. Under local finite presentation, `Scheme.Hom.mem_smoothLocus_iff_isSmoothAt` identifies smoothness at x ∈ U with formal smoothness over k of the coordinate algebra localized at the corresponding prime. It transports the affine stalk criterion along k ≃ Γ(Spec k, 𝒪). A field base makes local finite type imply local finite presentation, and its unique stalk is canonically isomorphic to the field.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Algebra/RegularSmooth/SmoothAt.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
