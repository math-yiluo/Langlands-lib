import Langlands.Analysis.ComplexAffinePowerIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.ExpDecay

/-! # The weighted split orbital kernel in Harris ball coordinates -/

noncomputable section

open Langlands.Analysis MeasureTheory Set
open scoped BigOperators ENNReal

set_option autoImplicit false

namespace Langlands.Shimura

/-- In the split ball model, the \(n\) compact eigenvalue coordinates contribute
real slopes `cosh t - (z i).re`, and the split imaginary coordinate has slope
`2 * sinh t`. The weight includes the corresponding split eigenvalue gaps. -/
def harrisSplitWeightedOrbitalKernel {n : ℕ} (z : Fin n → ℂ) (η t : ℝ) : ℝ≥0∞ :=
  let a := Real.cosh t
  let b (i : Fin n) := a - (z i).re
  let c := 2 * Real.sinh t
  let B (x : Fin n → ℝ) := -∑ i, (z i).im * x i
  let s := (n : ℝ) + 1 + η
  ENNReal.ofReal (c * ∏ i, (2 * b i)) *
    (∫⁻ x : Fin n → ℝ, (∫⁻ v : ℝ,
      ENNReal.ofReal (‖((a + ∑ i, b i * x i : ℝ) : ℂ) +
        ((B x + c * v : ℝ) : ℂ) * Complex.I‖ ^ (-s))) ∂positiveOrthantMeasure n)

/-- The gap-weighted split model has a uniform `cosh t ^ (-η)` bound and
therefore has finite integral on the positive split parameter ray. -/
def HarrisSplitWeightedOrbitalKernelStatement : Prop :=
  ∀ (n : ℕ) (η : ℝ), 0 < η →
    ∃ K : ℝ, 0 < K ∧ ∀ z : Fin n → ℂ, (∀ i, ‖z i‖ = 1) →
      (∀ t : ℝ, 0 < t → harrisSplitWeightedOrbitalKernel z η t ≤
        ENNReal.ofReal (K * Real.cosh t ^ (-η))) ∧
      (∫⁻ t in Ioi (0 : ℝ), harrisSplitWeightedOrbitalKernel z η t) < ∞

theorem harrisSplitWeightedOrbitalKernel_bound : HarrisSplitWeightedOrbitalKernelStatement := by
  intro n η hη
  let s := (n : ℝ) + 1 + η
  let D := ∏ i : Fin n, (s - 1 - ((i.val : ℝ) + 1))
  let K := (2 : ℝ) ^ n * (2 ^ s * (2 / (s - 1))) / D
  have hs : (n : ℝ) + 1 < s := lt_add_of_pos_right _ hη
  have hs' : 0 < s - 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hD : 0 < D := by
    apply Finset.prod_pos
    intro i _
    have hi : (i.val : ℝ) + 1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt i.isLt
    linarith
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K, hK, fun z hz => ?_⟩
  have hbound (t : ℝ) (ht : 0 < t) :
      harrisSplitWeightedOrbitalKernel z η t ≤ ENNReal.ofReal (K * Real.cosh t ^ (-η)) := by
    let a := Real.cosh t
    let b (i : Fin n) := a - (z i).re
    let c := 2 * Real.sinh t
    let B (x : Fin n → ℝ) := -∑ i, (z i).im * x i
    have ha₁ : 1 < a := Real.one_lt_cosh.mpr ht.ne'
    have ha : 0 < a := zero_lt_one.trans ha₁
    have hb (i : Fin n) : 0 < b i := by
      have h := Complex.abs_re_le_norm (z i)
      rw [hz i] at h
      exact sub_pos.mpr ((abs_le.mp h).2.trans_lt ha₁)
    have hc : 0 < c := mul_pos (by norm_num) (Real.sinh_pos_iff.mpr ht)
    have hbprod : 0 < ∏ i, b i := Finset.prod_pos fun i _ => hb i
    have hprod : (∏ i, (2 * b i)) = (2 : ℝ) ^ n * ∏ i, b i := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hscale : 0 ≤ c * ∏ i, (2 * b i) := by rw [hprod]; positivity
    have h := complexAffinePowerIntegralBound_orthant n b a c s B ha hb hc.ne' hs
    change ENNReal.ofReal (c * ∏ i, (2 * b i)) * _ ≤ _
    refine (mul_le_mul_right h _).trans_eq ?_
    rw [← ENNReal.ofReal_mul hscale, hprod, abs_of_pos hc]
    congr 1
    change c * ((2 : ℝ) ^ n * ∏ i, b i) *
        (2 ^ s * (2 / (s - 1)) / c * (a ^ ((n : ℝ) - (s - 1)) / ((∏ i, b i) * D))) =
      K * a ^ (-η)
    rw [show (n : ℝ) - (s - 1) = -η by dsimp [s]; ring]
    dsimp only [K]
    field_simp [hc.ne', hbprod.ne', hs'.ne', hD.ne']
  refine ⟨hbound, ?_⟩
  have hmajorant (t : ℝ) : Real.cosh t ^ (-η) ≤ (2 : ℝ) ^ η * Real.exp (-η * t) := by
    have hcosh : Real.exp t / 2 ≤ Real.cosh t := by
      rw [Real.cosh_eq]
      linarith [Real.exp_pos (-t)]
    calc
      _ ≤ (Real.exp t / 2) ^ (-η) :=
        Real.rpow_le_rpow_of_nonpos (div_pos (Real.exp_pos _) (by norm_num)) hcosh (by linarith)
      _ = _ := by
        rw [Real.div_rpow (Real.exp_pos _).le (by norm_num),
          Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul,
          ← Real.exp_mul, mul_comm t, mul_comm]
  let f (t : ℝ) := (K * (2 : ℝ) ^ η) * Real.exp (-η * t)
  have hf : IntegrableOn f (Ioi (0 : ℝ)) := (exp_neg_integrableOn_Ioi 0 hη).const_mul _
  have hfpos (t : ℝ) : 0 ≤ f t := by dsimp [f]; positivity
  have hfint := (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hfpos)).mp hf.2
  refine (lintegral_mono_ae ?_).trans_lt hfint
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
  refine (hbound t ht).trans (ENNReal.ofReal_le_ofReal ?_)
  exact (mul_le_mul_of_nonneg_left (hmajorant t) hK.le).trans_eq (mul_assoc _ _ _).symm

end Langlands.Shimura
