# The affine blow-ups over the affine opens of a scheme, and their gluing

Module `Hironaka.Scheme.BlowUp.Glue.AffineBlowUpFunctor`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For an ideal sheaf `I` on `X`, `affineBlowUpFunctor_obj` and `affineBlowUpFunctor_map` express the affine-open system as the blowups of the ideals of sections, with transitions induced by restriction. `specMap_presheaf_map_eq` identifies the spectrum of the restriction map `Γ(X, V) → Γ(X, U)` with the open inclusion `U ⊆ V` conjugated by the two isomorphisms `isoSpec`, so it is an open immersion (`isOpenImmersion_specMap_presheaf_map`). `equifibered_of_isPullback` takes as a hypothesis `H` that the open-restriction square of affine blow-ups is a pullback for every ring map whose `Spec` is an open immersion, and derives from it that every naturality square of `affineBlowUpNatTrans I` is a pullback, by pasting `H` with the square of isomorphisms `Spec Γ(X, U) ≅ U`. Given such squares `h`, `blowUpOf.ι I h U` is the colimit map of the affine blow-up over `U` into the glued scheme, `blowUpOf.ι_π` computes it over the base, and `blowUpOf.isPullback` identifies it with the pullback of the glued projection over `U`, i.e. `π⁻¹(U) ≅ affineBlowUp (I.ideal U)`.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/BlowUp/Glue/AffineBlowUpFunctor.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
