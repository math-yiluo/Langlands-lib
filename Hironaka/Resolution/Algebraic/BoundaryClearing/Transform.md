# The new ideal `I_0`

Module `Hironaka.Resolution.Algebraic.BoundaryClearing.Transform`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

With characteristic zero and maximum order of I equal to m, `Hironaka.BD.exceptionalDivisor_pow_mul_weakTransform` factors the total pullback through the mth power of the exceptional ideal on the first blow-up. Exact order along Z₋₁ identifies the weak transform with the marked transform, and divisibility gives the colon identity. Since this blow-up is an isomorphism, the total pullback still has order at most m. On the exceptional support the power contributes at least m, forcing order zero for the weak transform (`ord_weakTransform_eq_zero_of_mem_exceptional`).

Without characteristic or balancedness hypotheses, `strictTransform_eq_comap_saturate` identifies the strict transform of Eʲ with its saturation by Z₋₁, transported by that isomorphism. Its support is the set of points of Eʲ off Z₋₁ (`mem_support_saturate_iff`): their boundary and centre stalks coincide, and elsewhere the centre is a unit. Thus generic points of the strict transform map to unselected generic points (`exists_genericPoint_of_mem_genericPoints_strictTransform`), and the transformed order there is less than m (`ord_weakTransform_lt_of_mem_genericPoints`). For characteristic-zero D-balanced input with exact maximum order m this order is zero by the zero-or-m dichotomy (`ord_weakTransform_eq_zero_of_mem_genericPoints`). `isNonzeroEverywhere_comap_weakTransform` then gives nonvanishing along every irreducible component of the strict transform using the unit stalks at its generic points. See [Kol07, 58] and [Kol07, Lemma 102].

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/BoundaryClearing/Transform.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
