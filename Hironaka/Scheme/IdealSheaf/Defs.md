# Ideal sheaves on a scheme: stalks, order, invertibility, colon

Module `Hironaka.Scheme.IdealSheaf.Defs`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

At a point x, `stalkIdeal` takes the supremum of the images of the ideals of affine neighborhoods under the germ maps. The predicate `IsNonzeroEverywhere` asks that none of these stalk ideals is zero. The function `ord` takes the supremum in the extended naturals of the finite exponents m for which the stalk ideal is contained in the m-th power of the maximal ideal. The value is ⊤ exactly when the stalk ideal is zero.

An ideal satisfies `HironakaIsInvertible` if every point has an affine neighborhood where the ideal is principal with nonzerodivisor generator. The colon `hironakaColon I K` is `ofIdeals` applied to the affine sectionwise colons (I(U) : K(U)): the largest ideal sheaf whose sections over every affine open lie in them, which need not have those colons as its sections. The saturation `saturate` is the supremum of the colons by all natural powers of the denominator ideal.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/IdealSheaf/Defs.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- Renamed, because another part of the Library or one of its packages declares the same name: `AlgebraicGeometry.Scheme.IdealSheafData.IsInvertible` is `AlgebraicGeometry.Scheme.IdealSheafData.HironakaIsInvertible` here; `AlgebraicGeometry.Scheme.IdealSheafData.colon` is `AlgebraicGeometry.Scheme.IdealSheafData.hironakaColon` here.
- The header comment of the file says where it was copied from and what was changed.
