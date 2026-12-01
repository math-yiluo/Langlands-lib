# A finite extension of the constant field keeps the compact-support Euler characteristic

Module `Langlands.Correspondence.Laumon.ConstantExtensionEulerCharacteristicProof`.

## Statement

The theorem `Langlands.Henniart.Laumon.constantExtensionEulerCharacteristic` proves
`Langlands.Henniart.Laumon.ConstantExtensionEulerCharacteristicStatement` (module
`Langlands.Correspondence.Laumon.FourierRankComparisons`): for finite fields `k ⊂ k₁`
(`Algebra k k₁`), a prime `ℓ` different from their characteristic and a bounded constructible
complex `K` on the affine line `A = fourierLine k`,

`compactEulerCharacteristic k₁ ℓ (fourierLine k₁) (fourierBaseChange k ℓ k₁ K) =
compactEulerCharacteristic k ℓ (fourierLine k) K`,

that is, `χ_c(A_{k₁} ⊗ k̄₁, K_{k₁}) = χ_c(A ⊗ k̄, K)` for the pullback `K_{k₁}` of `K` along the
base change map `fourierLineBaseChange k k₁ : 𝔸¹_{k₁} ⟶ 𝔸¹_k`. Laumon uses this in the proof of
Proposition (2.3.1.1) (G. Laumon, *Transformation de Fourier, constantes d'équations
fonctionnelles et conjecture de Weil*, Publ. Math. IHÉS 65 (1987), p. 158), where the stalk of the
Fourier transform `K' = FTψ(K)` at a closed point of degree greater than one is computed over
its residue field.

## Proof

The square formed by `fourierLineBaseChange k k₁` and the structure morphisms of `𝔸¹_{k₁}` and
`𝔸¹_k` over `Spec k₁ ⟶ Spec k` is a pullback square: the affine line over `k₁` is the base change
of the affine line over `k` (Mathlib's `AffineSpace.isPullback_map`). The theorem is therefore
the case `X = A`, `X₁ = A_{k₁}`, `g = fourierLineBaseChange k k₁` of
`compactEulerCharacteristic_schemeUpperStar` (module
`Langlands.Correspondence.Laumon.CompactCohomologyBaseChange`), which compares
`dim H^n_c` degree by degree by pushing forward to the point `Spec k` and applying proper base
change along `Spec k₁ ⟶ Spec k`.
