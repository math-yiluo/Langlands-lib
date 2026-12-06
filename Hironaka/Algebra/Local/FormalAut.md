# Substitution automorphisms of `K⟦X₁, …, Xₙ⟧`

Module `Hironaka.Algebra.Local.FormalAut`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

Let K be a field, A = K⟦X₁, …, Xₙ⟧ and 𝔪 its maximal ideal. The file works with Mathlib's substitution maps `substAlgHom` (Xᵢ ↦ aᵢ, for a family a with `HasSubst a`, which over a field means aᵢ ∈ 𝔪). It defines `IsLocalRing.linearSubst` M (Xᵢ ↦ ∑ⱼ MᵢⱼXⱼ), `IsLocalRing.linearPart` a (the matrix of coefficients of Xⱼ in aᵢ) and `IsLocalRing.shiftSubst` i c (Xᵢ ↦ Xᵢ + c, the other variables fixed). A K-algebra automorphism g is of the form 1 + B (`IsLocalRing.IsOnePlus` B g) if it is a substitution and g(Xᵢ) − Xᵢ ∈ B for all i; `IsLocalRing.IsInvariantOnePlus` I B says g(I) ⊆ I for every such g ([Kol07, Notation 93]).

## Main results

- `IsLocalRing.bijective_substAlgHom_of_sub_X_mem_sq`: if aᵢ ≡ Xᵢ modulo 𝔪² for all i, the substitution is bijective. It moves an element of 𝔪ᵏ by an element of 𝔪ᵏ⁺¹ (`IsLocalRing.substAlgHom_sub_mem_pow_succ`); injectivity follows since A is 𝔪-adically Hausdorff, and surjectivity by successive approximation u_{k+1} = u_k + (f − φ(u_k)) and completeness.
- `IsLocalRing.bijective_substAlgHom_linearSubst`: linear substitution by an invertible matrix is bijective, with inverse the substitution by M⁻¹.
- `IsLocalRing.bijective_substAlgHom_iff_isUnit_linearPart`: for `HasSubst a`, the substitution is bijective if and only if `linearPart a` is invertible (Kollár's criterion). If it is invertible, the substitution factors as a linear substitution followed by one congruent to the identity modulo 𝔪². If it is singular, a nonzero linear form is sent into 𝔪², which is impossible for a ring automorphism, as it maps 𝔪² onto 𝔪².
- `IsLocalRing.continuous_iff_exists_substAlgHom`: with K discrete and A given the coefficientwise topology, a K-algebra endomorphism of A is continuous if and only if it is a substitution.
- `IsLocalRing.det_linearPart_shiftSubst`: the linear part of `shiftSubst i c` has determinant 1 + (coefficient of Xᵢ in c).
- `IsLocalRing.exists_onePlus_shift`: for K of characteristic zero, an ideal B ⊆ 𝔪, b ∈ B and an index i, there is q₀ ∈ ℚ such that for every rational q ≠ q₀ the substitution Xᵢ ↦ Xᵢ + q·b (other variables fixed) is an automorphism of the form 1 + B. The determinant 1 + q·β, β the coefficient of Xᵢ in b, vanishes for at most one q.

## Watch for

`IsInvariantOnePlus` asks only for g(I) ⊆ I, not equality. `IsOnePlus` takes λᵢ = 1 and bᵢ = g(Xᵢ) − Xᵢ in Kollár's description xᵢ ↦ xᵢ + λᵢbᵢ.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Algebra/Local/FormalAut.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
