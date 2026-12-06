# `K`-algebra endomorphisms of `K⟦X₁, …, Xₙ⟧` preserving the maximal ideal

Module `Hironaka.Algebra.Local.PowerSeriesEndomorphism`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

Let A = K⟦X₁, …, Xₙ⟧ for a field K, with maximal ideal 𝔪. A K-algebra endomorphism σ taking the variables into 𝔪 preserves every 𝔪ʳ and is substitution by their images (`eq_substAlgHom_of_forall_X_mem`). No continuity hypothesis is required. Agreement with substitution on polynomial truncations gives agreement modulo every 𝔪ʳ, hence equality by Krull intersection. In particular, `algHom_ext_of_forall_X_mem` gives equality of two endomorphisms agreeing on the variables if their common images lie in 𝔪.

If B ⊆ 𝔪 and σ(Xᵢ) − Xᵢ ∈ B for every i, then `sub_map_mem_of_forall_sub_X_mem` gives σ(f) − f ∈ B for every series f. On polynomials the congruence follows from the algebra homomorphism laws; truncation gives it modulo B + 𝔪ʳ for every r, and Krull intersection in A/B gives the result.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Algebra/Local/PowerSeriesEndomorphism.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
