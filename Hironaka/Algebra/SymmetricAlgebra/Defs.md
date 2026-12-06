# The grading of the symmetric algebra

Module `Hironaka.Algebra.SymmetricAlgebra.Defs`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For a module M over a commutative ring R, `SymmetricAlgebra.hironakaGrading` defines Symⁿ_R M as the nth submodule power of the image of the canonical map ι : M → Sym_R M. `hironakaGradedAlgebra` gives the associated graded-algebra structure. The inverse to the sum of inclusions is the lift of the degree-one map into the direct sum; induction on submodule powers proves that it sends each graded piece to its own summand. `gradingZeroEquiv` identifies the degree-zero piece with R via the injective scalar map, whose image is the zeroth submodule power.

For φ : R → S and φ-semilinear f : M → N, `SymmetricAlgebra.gradedMap` sends constants along φ and generators along f. The lift preserves degree by induction on submodule powers.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Algebra/SymmetricAlgebra/Defs.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- Renamed, because another part of the Library or one of its packages declares the same name: `SymmetricAlgebra.grading` is `SymmetricAlgebra.hironakaGrading` here; `SymmetricAlgebra.gradedAlgebra` is `SymmetricAlgebra.hironakaGradedAlgebra` here; `SymmetricAlgebra.algebraOfRingHom` is `SymmetricAlgebra.hironakaAlgebraOfRingHom` here.
- The header comment of the file says where it was copied from and what was changed.
