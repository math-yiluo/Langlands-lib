# Degree zero of the graded Rees algebra, and finite type

Module `Hironaka.Scheme.BlowUp.Rees.DegreeZero`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For a commutative ring `R` and an ideal `I`, the file describes the ring isomorphism `reesAlgebra.gradingZeroEquiv I : grading I 0 ≃+* R` (defined in `Hironaka.Scheme.BlowUp.Rees.Defs`) and uses it to get finite type of the Rees algebra over its degree-zero piece.

`reesAlgebra.gradingZeroEquiv_apply` says the isomorphism takes the constant coefficient, and `reesAlgebra.coe_gradingZeroEquiv_symm` that its inverse sends `r` to the constant polynomial `C r`. `reesAlgebra.algebraMap_gradingZeroEquiv_symm` is the triangle: composing the inverse with the grading-induced map `grading I 0 → reesAlgebra I` gives `algebraMap R (reesAlgebra I)`. All three hold by definition. The instance `reesAlgebra.isScalarTower_gradingZero` records the same fact as `IsScalarTower R (grading I 0) (reesAlgebra I)`.

`reesAlgebra.finiteType_of_fg`: if `I.FG`, then `reesAlgebra I` is of finite type over `grading I 0`, for the grading-induced algebra structure. Proof: Mathlib's `reesAlgebra.fg` gives finite type over `R`, and `Algebra.FiniteType.of_restrictScalars_finiteType` moves it up the scalar tower.

The file cites [Hau14, Definition 4.6] for the Rees algebra.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/BlowUp/Rees/DegreeZero.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
