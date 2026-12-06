# The graded Rees algebra

Module `Hironaka.Scheme.BlowUp.Rees.Defs`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`reesAlgebra.grading I n` selects the Rees polynomials supported in degree `n`. By `mem_grading_iff_exists` these are precisely `ct^n` for `c ∈ I^n`. `reesAlgebra.component` extracts that monomial from each polynomial. The components preserve multiplication in the sum degree and give a direct sum decomposition by coefficient extraction and polynomial reconstruction (`isInternal_grading`). `gradingZeroEquiv` identifies the constant component with `R`, by taking the constant coefficient and its inverse constant-polynomial map.

For a ring homomorphism `φ : R → S` extending `I` into `J`, `reesAlgebra.mapOfLe` maps coefficients by `φ`. The image of each coefficient lies in the expected ideal power because ideal extension commutes with powers, so this is a graded ring homomorphism. The assumption is containment here, not equality.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/BlowUp/Rees/Defs.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
