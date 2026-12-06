# A coefficient field of the completion

Module `Hironaka.Algebra.Local.CoefficientField`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

Let R be a Noetherian local ring, K its residue field and R̂ its maximal-ideal-adic completion. `IsLocalRing.residueFieldEquiv` identifies K with the residue field of R̂. `IsLocalRing.IsCoefficientAlgebra` says that a K-algebra structure on R̂ is a section of the residue map; for any such structure every y ∈ R̂ is a constant plus an element of the maximal ideal (`IsLocalRing.sub_algebraMap_mem_maximalIdeal`). If R is a ℚ-algebra, `IsLocalRing.exists_coefficientField` gives a ring map σ : K → R̂ whose residue is that isomorphism. A field over ℚ is formally smooth (`IsLocalRing.formallySmooth_rat_of_field`) by passing from a transcendence basis to a separable algebraic extension; formal smoothness then lifts the residue isomorphism to the adically complete ring. `IsLocalRing.coefficientField` chooses one lift. Subtracting the lift of an element's residue leaves an element of the maximal ideal (`IsLocalRing.sub_coefficientField_mem_maximalIdeal`). This does not assert a unique lift.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Algebra/Local/CoefficientField.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
