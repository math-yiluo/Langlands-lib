# Blowing up a product centre: the generic layer

Module `Hironaka.Scheme.BlowUp.ProductCenter`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`HironakaIsInvertible.of_mul` reflects invertibility of a product to each ideal using the affine ring criterion; `of_pow` does so for positive powers. `affineBlowUpAlgebra.algebraMap_mem_nonZeroDivisors_of_mem` preserves a base nonzerodivisor in the chart algebra through its injection into the localization. This makes `isInvertible_comap_of_charts` applicable to a morphism covered by open blowup charts with the specified projection ring maps: an invertible ideal downstairs pulls back to an invertible ideal there.

The universal-property statements are proved for arbitrary morphisms carrying the relevant clauses: `isInvertible_comap_mul_comp` (if `I` pulls back invertibly along `b′ ≫ b` and `J.comap b` along `b′`, then `I * J` pulls back invertibly along `b′ ≫ b`), `existsUnique_lift_comp` (if `b` is universal for `I` and `b′` for `J.comap b`, then `b′ ≫ b` is universal for `I * J`), and `exists_iso_of_universal` (two admissible universal morphisms for the same centre are isomorphic over the base by a unique isomorphism). `IsBlowUp.comp` packages the first two: if `b` is a blowup along `I`, `b′` a blowup along `J.comap b`, and `I` pulls back invertibly along `b′ ≫ b`, then `b′ ≫ b` is a blowup along `I * J`. An admissible map for `IJ` first lifts through `b` since both factors pull back invertibly, then through `b′` since the pullback of `J` is still invertible; uniqueness holds at both steps. `IsBlowUp.exists_iso` uses mutual lifts to identify two blowups along one centre over the base; `comp_iso` transports the universal property across an isomorphism of bases.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/BlowUp/ProductCenter.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- Renamed, because another part of the Library or one of its packages declares the same name: `AlgebraicGeometry.Scheme.IdealSheafData.IsInvertible.of_mul` is `AlgebraicGeometry.Scheme.IdealSheafData.HironakaIsInvertible.of_mul` here; `AlgebraicGeometry.Scheme.IdealSheafData.IsInvertible.of_pow` is `AlgebraicGeometry.Scheme.IdealSheafData.HironakaIsInvertible.of_pow` here.
- The header comment of the file says where it was copied from and what was changed.
