# Kollár's Proposition 94: ideals invariant under the automorphisms of the form `1 + B`

Module `Hironaka.Algebra.Local.Prop94`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

Let A = K⟦X₁, …, Xₙ⟧ for a characteristic-zero field K, and let I, B be ideals with B ⊆ 𝔪. Kollár's Proposition 94 is proved in `isInvariantOnePlus_iff_mul_D_le` and `isInvariantOnePlus_iff_forall_pow_mul_Dpow_le`. The following are equivalent:
- g(I) ⊆ I for every substitution automorphism g with g(Xᵢ) − Xᵢ ∈ B for all i;
- BD(I) ⊆ I;
- BʲDʲ(I) ⊆ I for every j ≥ 1.

The first-order containment gives all higher ones by induction using Leibniz (`pow_mul_Dpow_le`, valid in a regular local ℚ-algebra with regular coordinates). The higher containments put all Taylor terms of g(f) for f ∈ I in I to every finite order, and Krull intersection gives g(f) ∈ I.

Conversely, substitute Xᵢ + qb for Xᵢ, with b ∈ B and nonzero rational q avoiding the possible exceptional value. The first N Taylor coefficients are recovered modulo I + 𝔪ᴺ⁺¹ by inverting the Vandermonde matrix after removing the constant term and dividing each row by its nonzero scalar. Krull intersection gives b∂ᵢf ∈ I, and these elements give the first-order containment. Taking B = MCₘ(I) gives `isMCInvariant_iff_isInvariantOnePlus` under the same maximal-ideal hypothesis on B.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Algebra/Local/Prop94.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
