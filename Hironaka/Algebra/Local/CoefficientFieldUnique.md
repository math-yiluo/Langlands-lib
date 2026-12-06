# Uniqueness of algebra maps into a separated local ring with equal residues

Module `Hironaka.Algebra.Local.CoefficientFieldUnique`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

Let A be formally unramified over a commutative ring k and B a local k-algebra separated for its maximal-ideal-adic topology. If two k-algebra maps A → B agree after reduction to the residue field, they are equal (`IsLocalRing.algHom_ext_of_residue_eq`).

Inductively, agreement modulo 𝔪ⁿ implies agreement modulo 𝔪ⁿ⁺¹ because 𝔪ⁿ/𝔪ⁿ⁺¹ is square-zero for n ≥ 1, so formal unramifiedness makes the two lifts equal. Adic separatedness then kills their difference. This is a uniqueness statement and assumes neither that B is complete nor that a lift exists.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Algebra/Local/CoefficientFieldUnique.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
