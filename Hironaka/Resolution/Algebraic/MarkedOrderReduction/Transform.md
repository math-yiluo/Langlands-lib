# The monomial split under a smooth blow-up of order at least the mark

Module `Hironaka.Resolution.Algebraic.MarkedOrderReduction.Transform`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

Let Z be a center of a marked blow-up of order at least m on a characteristic-zero triple, with projection π and exceptional ideal F. `blowUpTriple` is the induced triple with the marked transform as ideal and the total transform as ordered boundary. `exceptionalDivisor_pow_mul_markedTransform` gives F^m·I′ = π*I.

`nonmonomialPart_controlledTransform_eq` compares the nonmonomial factors of `(π*J : F^c)` and π*J relative to the new boundary, when the pullback is everywhere nonzero and F^c divides it. Their difference is multiplication by F^c, an invertible monomial of the new boundary. The pullback of M(I) is also such a monomial (`exists_comap_monomialPart_eq_monomial`): it is invertible and supported on the strict transforms and the exceptional divisor. Consequently `nonmonomialPart_markedTransform` identifies the new nonmonomial factor of the marked transform of I with the nonmonomial factor of π*N(I), not with π*N(I) itself. `nonmonomialPart_markedTransform_eq_weakTransform` allows the weak transform of N(I) on the right, and `nonmonomialPart_markedTransform_of_le_ord` allows its marked transform at any control bounded by its order along Z.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/MarkedOrderReduction/Transform.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
