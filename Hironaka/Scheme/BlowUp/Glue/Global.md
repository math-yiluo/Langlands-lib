# The universal property of the blow-up from the affine statements

Module `Hironaka.Scheme.BlowUp.Glue.Global`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`blowUp.comap_exceptionalDivisor_ι` restricts the exceptional ideal to the corresponding affine exceptional ideal. Invertibility is local on open immersions by transporting affine section rings and their generators, so the affine blowup results give `blowUp.isInvertible_comap_π` on the whole blowup.

For `f : Y → X` pulling `I` back to an invertible ideal, `blowUp.localLift` uses the affine universal property over each inverse image of an affine open of `X`. The restriction of any global lift factors through the same affine component because its image lies over that open, so affine uniqueness gives `blowUp.hom_ext`. On overlaps invertibility persists under restriction and that uniqueness makes the local lifts agree. Gluing proves `blowUp.existsUnique_lift`. `blowUp.isBlowUp` packages this property with invertibility of the extended center.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/BlowUp/Glue/Global.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- Renamed, because another part of the Library or one of its packages declares the same name: `AlgebraicGeometry.Scheme.IdealSheafData.IsInvertible.of_forall_comap_isOpenImmersion` is `AlgebraicGeometry.Scheme.IdealSheafData.HironakaIsInvertible.of_forall_comap_isOpenImmersion` here.
- The header comment of the file says where it was copied from and what was changed.
