# Surjectivity of `Φ : K⟦X⟧ → R̂`

Module `Hironaka.Algebra.Local.Cohen`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

Let R be Noetherian local, with residue field K and completion R̂. Suppose x is a finite generating tuple of the maximal ideal and the K-algebra structure on R̂ splits its residue map. Then `IsLocalRing.cohenMap_surjective_of_residue` proves that evaluation of formal series at the completed xᵢ maps K⟦X⟧ onto R̂. It does not need the length of x to equal the dimension.

At each degree a, `IsLocalRing.exists_isHomogeneous_sub_cohenMap_mem` represents a remainder in the a-th maximal-ideal power modulo the next power by a homogeneous polynomial of degree a. The proof uses the monomials in the generators and lifts the residues of the coefficients. The polynomials chosen by `IsLocalRing.approxPoly` determine `IsLocalRing.approxSeries`; its truncations are the partial sums, and their images agree with the target modulo each power. Adic separatedness gives equality. `IsLocalRing.cohenMap_surjective` uses the chosen coefficient section when R is a ℚ-algebra.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Algebra/Local/Cohen.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
