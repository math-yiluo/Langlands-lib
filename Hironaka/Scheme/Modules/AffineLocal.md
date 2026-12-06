# Finite presentation from the affine opens

Module `Hironaka.Scheme.Modules.AffineLocal`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

Let F be a sheaf of modules on a scheme X. For an affine open U, `hironakaPresentationOverOfRestrict` turns a presentation of the restriction of F to Spec Γ(X, U) into a presentation of `F.over U`, by transporting it along the isomorphism U ≅ Spec Γ(X, U) (`restrictιIso`) and the equivalence `overEquiv U` (`overIso`), both of which preserve colimits and the unit. The index sets of generators and relations are unchanged, so a finite presentation stays finite (`isFinite_presentationOverOfRestrict`).

## Main results

- `isFinitePresentation_of_forall_affine`: if for every affine open U the restriction of F to Spec Γ(X, U) has a finite presentation, then F is of finite presentation in Mathlib's sense (`SheafOfModules.IsFinitePresentation`, hence quasi-coherent and of finite type). The proof uses the family of all affine opens, which covers X, with the transported presentations.
- `exists_isFinite_presentation_restrict`: for an affine open V, if the counit `fromTildeΓ` of the restriction of F to Spec Γ(X, V) is an isomorphism and Γ(F, V) is a finitely presented Γ(X, V)-module, that restriction has a finite presentation; it is Mathlib's `presentationTilde` built from finite generators and relations.
- `finite_moduleSpecΓ_of_generatingSections`: on Spec R, a sheaf of modules M with `fromTildeΓ` an isomorphism and a finite family of generating sections has finitely generated global sections. The epimorphism from the free sheaf on the generators is sent by the tilde–global-sections adjunction to a map whose tilde is an epimorphism; since tilde reflects epimorphisms, the map on global sections from the free module on the finite index set is surjective.
- `exists_isAffineOpen_finite_sections`: if F is quasi-coherent and of finite type, every point x has an affine open neighbourhood U with Γ(F, U) a finitely generated Γ(X, U)-module. One picks an open W ∋ x with finitely many local generators, an affine open U ⊆ W containing x, and transports the generators to Spec Γ(X, U), where the previous result applies.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/Modules/AffineLocal.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- Renamed, because another part of the Library or one of its packages declares the same name: `AlgebraicGeometry.Scheme.Modules.presentationOverOfRestrict` is `AlgebraicGeometry.Scheme.Modules.hironakaPresentationOverOfRestrict` here.
- The header comment of the file says where it was copied from and what was changed.
