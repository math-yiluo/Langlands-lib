# A blow-up is a closed subscheme of a projective bundle

Module `Hironaka.Scheme.ProjectiveBundle.BlowUp`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

On an affine open U, `Scheme.IdealSheafData.symToRees` sends a symmetric-algebra generator in degree one to the corresponding degree-one Rees element of I(U). It is surjective by `symToRees_surjective`: all monomials c tⁿ with c in I(U)ⁿ lie in the image, by induction on n, and they generate the Rees algebra additively. The irrelevant-ideal condition gives the induced map `blowUpChart`, a closed immersion over Spec Γ(X,U) by the chart theorem for surjective graded maps.

When the module sheaf associated to I is quasi-coherent, `blowUpChart_naturality` follows by comparing the graded maps on scalars and generators under affine restriction. The chart embeddings form `blowUpNatTrans`; gluing it gives `blowUpToProjectiveBundle`. This map lies over X (`blowUpToProjectiveBundle_π`) and is a closed immersion (`isClosedImmersion_blowUpToProjectiveBundle`, [Sta, Tag 02NS]): over the chart of each affine open U of the bundle it is the pullback of `blowUpChart`, and being a closed immersion is local on the target.

For X locally Noetherian, the ideal sheaf viewed as a module is quasi-coherent of finite type by its finite local presentations. Its projective bundle and the closed immersion just constructed witness `Scheme.IdealSheafData.isProjective_blowUpπ` in the sense of `HironakaIsProjective`. The lemma `HironakaIsProjective.isIso_comp` also transports such a witness along an isomorphism of the source.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/ProjectiveBundle/BlowUp.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- Renamed, because another part of the Library or one of its packages declares the same name: `AlgebraicGeometry.IsProjective.isIso_comp` is `AlgebraicGeometry.HironakaIsProjective.isIso_comp` here.
- The header comment of the file says where it was copied from and what was changed.
