import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussRootExponent
import Langlands.Global.Factors.HeckeCompletedLFunctionReciprocal

/-! # The finite Euler normalization of the Gauss root character -/

noncomputable section

set_option autoImplicit false

open Langlands.Global Langlands.Global.HeckeEulerProduct
open scoped NumberField

namespace Langlands.KazhdanPatterson

universe u

variable {K : Type u} [Field K] [NumberField K]
variable {S : Finset (FinitePlace K)} {n : ℕ}

local notation "P" => Fin 2 → ℂ
local notation "R[" K ", " S "]" => Set.integer (R := 𝓞 K) (S : Set (FinitePlace K)) K

/-- The Gauss root-power character at the flat parameter `ν`. -/
def kpRankTwoGaussShiftedRootCharacter (n : ℕ) (χ : HeckeCharacter K) (ν : P) :
    HeckeCharacter K :=
  kpGaussRootCharacter n χ * HeckeCharacter.normPower K ((n : ℂ) * kpRankTwoRootGap ν)

/-- The shifted root character is the root character of the norm-twisted Hecke extension. -/
theorem kpRankTwoGaussShiftedRootCharacter_eq (χ : HeckeCharacter K) (ν : P) :
    kpRankTwoGaussShiftedRootCharacter n χ ν =
      kpGaussRootCharacter n (χ * HeckeCharacter.normPower K (-(n : ℂ) * kpRankTwoRootGap ν)) :=
  (kpGaussRootCharacter_twist χ (kpRankTwoRootGap ν)).symm

private theorem inverseEulerProduct_mul_normPower (χ : HeckeCharacter K) (s t : ℂ) :
    inverseEulerProduct (χ * HeckeCharacter.normPower K t) s = inverseEulerProduct χ (s + t) := by
  unfold inverseEulerProduct
  congr 1
  funext v
  apply inv_injective
  rw [← lFactor_eq, ← lFactor_eq, finiteTateFactor_mul_normPower]

/-- An entire product of archimedean denominators converts the completed positive-root
factor to the finite Euler product on the positive chamber. Multiplication by the
reciprocal finite Euler product of the shifted character then gives `1`. -/
theorem exists_kpRankTwoGaussEulerNormalizer [NeZero n] [IsPrincipalIdealRing R[K, S]]
    {φ : KPGaussSeriesCharacter K S n} {χ : HeckeCharacter K} (hχ : φ.IsHeckeExtension χ)
    {σ : ℝ} (hφ : φ.HasAbsoluteExponent σ) {Λ : ℂ → ℂ}
    (hΛ : (kpGaussRootCharacter n χ).IsCompletedLFunction Λ) :
    ∃ H : P → ℂ, Differentiable ℂ H ∧
      ∀ ν ∈ kpRankTwoGaussPositiveChamber σ,
        AnalyticAt ℂ Λ (1 + (n : ℂ) * kpRankTwoRootGap ν) →
        H ν * Λ (1 + (n : ℂ) * kpRankTwoRootGap ν) *
          inverseEulerProduct (kpRankTwoGaussShiftedRootCharacter n χ ν) 1 = 1 := by
  obtain ⟨H, hH, hEuler⟩ :=
    hΛ.exists_mul_mul_eq_one
      (norm_finiteComponent_uniformizer_of_norm_onIdeles (norm_kpGaussRootCharacter_onIdeles hχ hφ))
  let t (ν : P) := 1 + (n : ℂ) * kpRankTwoRootGap ν
  have ht : Differentiable ℂ t :=
    (kpRankTwoRootGap.toContinuousLinearMap.differentiable.const_mul _).const_add _
  refine ⟨H ∘ t, hH.comp ht, fun ν hν hΛν => ?_⟩
  change 1 < σ + (kpRankTwoRootGap ν).re at hν
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hpos : 1 < (n : ℝ) * (σ - 1) + (t ν).re := by
    simp only [t, Complex.add_re, Complex.one_re, Complex.mul_re, Complex.natCast_re,
      Complex.natCast_im, zero_mul, sub_zero]
    linarith [mul_pos hn (sub_pos.mpr hν)]
  simp only [Function.comp_apply, kpRankTwoGaussShiftedRootCharacter, inverseEulerProduct_mul_normPower]
  rw [mul_comm (H (t ν)), mul_assoc]
  exact hEuler (t ν) hpos hΛν

end Langlands.KazhdanPatterson
