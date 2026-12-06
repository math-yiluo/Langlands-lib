# D-balanced ideals and ideal sheaves

Module `Hironaka.Resolution.Algebraic.Balanced.Basic`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`Ideal.IsDBalanced` defines differential balancedness for an ideal J in a commutative k-algebra: for every i < m, the mth power of the ith intrinsic derivative ideal DⁱJ lies in Jᵐ⁻ⁱ. `AlgebraicGeometry.Scheme.IdealSheafData.IsDBalanced` gives the same definition for ideal sheaves on a scheme over a field. Both `isDBalanced_iff` lemmas are definitional. The unit ideal is balanced at every mark since its powers are unit ideals, and every ideal is balanced at mark zero because the conditions are vacuous. Unlike the setting of [Kol07, Definition 83; 52], the definition itself does not require m to be the maximum order.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Balanced/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
