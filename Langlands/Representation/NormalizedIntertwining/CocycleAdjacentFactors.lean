import Langlands.Representation.NormalizedIntertwining.CocycleAdjacentWeyl
import Langlands.Representation.NormalizedIntertwining.NormalizingFactor

/-! # The two normalizing factors for an adjacent swap -/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear RankinSelberg
open scoped Polynomial

universe uF

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} (T : F.TopologicalData)
  {N : ℕ} (B : BlockShape N) {i j : Fin B.length}

/-- The product of two gamma values with crossed dual L-polynomials gives the
product of inverse normalizing factors after clearing denominators. -/
theorem adjacent_gammaProduct (hij : i.val + 1 = j.val)
    (L₁ L₂ : Fin B.length → Fin B.length → ℂ[X])
    (e₁ e₂ : Fin B.length → Fin B.length → ℂˣ × ℤ)
    (s : Fin B.length → ℂ) {γ₁ γ₂ : ℂ}
    (hγ₁ : (L₂ i j).eval (spectralPoint T.residueCardinality (1 - (s i - s j))) * γ₁ =
      (L₁ i j).eval (spectralPoint T.residueCardinality (s i - s j)) *
        epsilonMonomial T.residueCardinality (e₁ i j).1 (e₁ i j).2 (s i - s j))
    (hγ₂ : (L₁ i j).eval (spectralPoint T.residueCardinality (1 + (s i - s j))) * γ₂ =
      (L₂ i j).eval (spectralPoint T.residueCardinality (s j - s i)) *
        epsilonMonomial T.residueCardinality (e₂ i j).1 (e₂ i j).2 (s j - s i)) :
    (normalizingNumerator T (Equiv.swap i j) L₂ (permutedParameter (Equiv.swap i j) s) *
        normalizingNumerator T (Equiv.swap i j) L₁ s) * (γ₂ * γ₁) =
      normalizingDenominator T (Equiv.swap i j) L₂ e₂ (permutedParameter (Equiv.swap i j) s) *
        normalizingDenominator T (Equiv.swap i j) L₁ e₁ s := by
  have hτ : (Equiv.swap i j : Equiv.Perm (Fin B.length))⁻¹ = Equiv.swap i j :=
    Equiv.symm_swap i j
  simp only [normalizingNumerator, normalizingDenominator, permutationInversions_adjacent B hij,
    Finset.prod_singleton, permutedParameter, hτ, Equiv.swap_apply_left, Equiv.swap_apply_right]
  rw [show 1 + s j - s i = 1 - (s i - s j) by ring,
    show 1 + s i - s j = 1 + (s i - s j) by ring,
    mul_comm γ₂ γ₁, mul_mul_mul_comm, hγ₁, hγ₂, mul_comm]

end Langlands.NormalizedIntertwining
