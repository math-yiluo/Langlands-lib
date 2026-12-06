# Graded maps out of the symmetric algebra

Module `Hironaka.Algebra.SymmetricAlgebra.Lift`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

Let M be an R-module over a commutative ring and let A be a commutative R-algebra graded by nonnegative integers. `SymmetricAlgebra.gradedLift` takes an R-linear map g : M → A with image in A₁ to a graded ring map Sym_R M → A. `gradedLift_apply` identifies its value with that of the ordinary symmetric-algebra lift. Preservation of degree follows by induction on powers of the submodule of generators: constants land in degree zero, addition stays in a graded piece, and multiplication by a generator raises the degree by one. The declaration does not require the lift to be surjective.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Algebra/SymmetricAlgebra/Lift.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
