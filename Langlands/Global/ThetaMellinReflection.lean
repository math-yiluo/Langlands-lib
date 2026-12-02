import Langlands.Global.RankinSelberg.UnequalAnalyticHolomorphy
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # Mellin continuation by a reflected theta identity with zero terms -/

noncomputable section

open MeasureTheory Set

set_option autoImplicit false

namespace Langlands.Global.ThetaMellin

open RankinSelbergGlobal.UnequalAnalytic

/-- The integrability conditions on the positive log-radius ray. -/
def HasExponentialMoments (θ : ℝ → ℂ) : Prop :=
  AEStronglyMeasurable θ (volume.restrict (Ioi (0 : ℝ))) ∧
  ∀ σ : ℝ, IntegrableOn (fun t : ℝ => ‖θ t‖ * Real.exp (σ * t)) (Ioi (0 : ℝ))

/-- The entire part on the positive ray in the logarithmic radial variable. -/
def upperMellin (θ : ℝ → ℂ) (s : ℂ) : ℂ :=
  ∫ t : ℝ in Ioi (0 : ℝ), θ t * Complex.exp (s * t)

/-- The continued Mellin transform, obtained by reflecting the negative ray and integrating
its two zero terms. -/
def continuedMellin (n : ℕ) (θ θ' : ℝ → ℂ) (k k' : ℂ) (s : ℂ) : ℂ :=
  upperMellin θ s + upperMellin θ' ((n : ℂ) - s) + k' / (s - n) - k / s

/-- The reflected theta identity yields convergent integrals on the right, meromorphic
continuation by the two positive-ray integrals and the zero terms, and reflection at `n/2`. -/
def ThetaMellinReflectionStatement : Prop :=
  ∀ (n : ℕ) (θ θ' : ℝ → ℂ) (k k' : ℂ),
    HasExponentialMoments θ → HasExponentialMoments θ' →
    (∀ t : ℝ, θ t + k = Complex.exp (-(n : ℂ) * t) * (θ' (-t) + k')) →
    Meromorphic (continuedMellin n θ θ' k k') ∧
    Meromorphic (continuedMellin n θ' θ k' k) ∧
    (∀ s : ℂ, (n : ℝ) < s.re →
      (Integrable (fun t : ℝ => θ t * Complex.exp (s * t)) ∧
        (∫ t : ℝ, θ t * Complex.exp (s * t)) = continuedMellin n θ θ' k k' s) ∧
      (Integrable (fun t : ℝ => θ' t * Complex.exp (s * t)) ∧
        (∫ t : ℝ, θ' t * Complex.exp (s * t)) = continuedMellin n θ' θ k' k s)) ∧
    ∀ s : ℂ, continuedMellin n θ θ' k k' s = continuedMellin n θ' θ k' k ((n : ℂ) - s)

private theorem upperMellin_differentiable {θ : ℝ → ℂ} (h : HasExponentialMoments θ) :
    Differentiable ℂ (upperMellin θ) :=
  differentiable_integral_mul_cexp h.1 aestronglyMeasurable_id h.2

private theorem meromorphic_continuedMellin (n : ℕ) {θ θ' : ℝ → ℂ} (k k' : ℂ)
    (hθ : HasExponentialMoments θ) (hθ' : HasExponentialMoments θ') :
    Meromorphic (continuedMellin n θ θ' k k') := by
  intro s
  have hA := (upperMellin_differentiable hθ).analyticAt s
  have hB := (upperMellin_differentiable hθ').analyticAt ((n : ℂ) - s)
  have hreflect : AnalyticAt ℂ (fun z : ℂ => (n : ℂ) - z) s := analyticAt_const.sub analyticAt_id
  have hshift : AnalyticAt ℂ (fun z : ℂ => z - (n : ℂ)) s := analyticAt_id.sub analyticAt_const
  exact ((hA.meromorphicAt.add (hB.comp hreflect).meromorphicAt).add
    ((MeromorphicAt.const k' s).div hshift.meromorphicAt)).sub
    ((MeromorphicAt.const k s).div analyticAt_id.meromorphicAt)

set_option maxHeartbeats 600000 in
private theorem classical_mellin (n : ℕ) {θ θ' : ℝ → ℂ} (k k' : ℂ)
    (hθ : HasExponentialMoments θ) (hθ' : HasExponentialMoments θ')
    (hpoisson : ∀ t : ℝ, θ t + k = Complex.exp (-(n : ℂ) * t) * (θ' (-t) + k'))
    (s : ℂ) (hs : (n : ℝ) < s.re) :
    Integrable (fun t : ℝ => θ t * Complex.exp (s * t)) ∧
      (∫ t : ℝ, θ t * Complex.exp (s * t)) = continuedMellin n θ θ' k k' s := by
  let f : ℝ → ℂ := fun t => θ t * Complex.exp (s * t)
  let g : ℝ → ℂ := fun t => θ' t * Complex.exp (((n : ℂ) - s) * t)
  let e : ℝ → ℂ := fun t => k' * Complex.exp ((s - n) * t)
  let e₀ : ℝ → ℂ := fun t => k * Complex.exp (s * t)
  have hf : IntegrableOn f (Ioi (0 : ℝ)) := integrable_mul_cexp hθ.1 aestronglyMeasurable_id hθ.2 s
  have hg : IntegrableOn g (Ioi (0 : ℝ)) :=
    integrable_mul_cexp hθ'.1 aestronglyMeasurable_id hθ'.2 ((n : ℂ) - s)
  have hgn : IntegrableOn (fun t => g (-t)) (Iic (0 : ℝ)) := by
    have hg' : IntegrableOn g (Ioi (-(0 : ℝ))) := by simpa only [neg_zero] using hg
    exact Iff.mpr (integrableOn_Iic_iff_integrableOn_Iio
      (μ := volume) (f := fun t : ℝ => g (-t)) (b := 0)) hg'.comp_neg_Iio
  have hs₀ : 0 < s.re := lt_of_le_of_lt (Nat.cast_nonneg n) hs
  have hsₙ : 0 < (s - (n : ℂ)).re := by simpa only [Complex.sub_re, Complex.natCast_re, sub_pos] using hs
  have he : IntegrableOn e (Iic (0 : ℝ)) := (integrableOn_exp_mul_complex_Iic hsₙ 0).const_mul k'
  have he₀ : IntegrableOn e₀ (Iic (0 : ℝ)) := (integrableOn_exp_mul_complex_Iic hs₀ 0).const_mul k
  have hpoint : f = fun t => g (-t) + e t - e₀ t := by
    funext t
    have h := eq_sub_iff_add_eq.mpr (hpoisson t)
    have hexp : Complex.exp (-(n : ℂ) * t) * Complex.exp (s * t) =
        Complex.exp ((s - n) * t) := by
      rw [← Complex.exp_add]
      congr 1
      ring
    have hneg : ((n : ℂ) - s) * (-(t : ℂ)) = (s - n) * t := by ring
    change θ t * Complex.exp (s * t) = _
    rw [h]
    calc
      _ = θ' (-t) * (Complex.exp (-(n : ℂ) * t) * Complex.exp (s * t)) +
          k' * (Complex.exp (-(n : ℂ) * t) * Complex.exp (s * t)) - k * Complex.exp (s * t) := by ring
      _ = _ := by simp only [g, e, e₀, hexp, Complex.ofReal_neg, hneg]
  have hfneg : IntegrableOn f (Iic (0 : ℝ)) := by
    rw [hpoint]
    exact (hgn.add he).sub he₀
  have hI : Integrable f := by
    have h := integrableOn_union.mpr ⟨hf, hfneg⟩
    simpa only [← compl_Ioi, union_compl_self, integrableOn_univ] using h
  refine ⟨hI, ?_⟩
  change (∫ t, f t) = _
  have hdecomp : (∫ t, f t) = (∫ t in Ioi (0 : ℝ), f t) + ∫ t in Iic (0 : ℝ), f t := by
    simpa only [compl_Ioi] using (integral_add_compl measurableSet_Ioi hI).symm
  have hnegative : (∫ t in Iic (0 : ℝ), f t) =
      upperMellin θ' ((n : ℂ) - s) + k' / (s - n) - k / s := by
    have hsplit : (∫ t in Iic (0 : ℝ), f t) =
        (∫ t in Iic (0 : ℝ), g (-t) + e t) - (∫ t in Iic (0 : ℝ), e₀ t) := by
      rw [hpoint]
      exact integral_sub (hgn.add he) he₀
    have hsum : (∫ t in Iic (0 : ℝ), g (-t) + e t) =
        (∫ t in Iic (0 : ℝ), g (-t)) + (∫ t in Iic (0 : ℝ), e t) :=
      integral_add hgn he
    rw [hsplit, hsum, integral_comp_neg_Iic, neg_zero]
    have hconst : (∫ t in Iic (0 : ℝ), e t) = k' / (s - n) := by
      simp only [e, integral_const_mul, integral_exp_mul_complex_Iic hsₙ, Complex.ofReal_zero,
        mul_zero, Complex.exp_zero, div_eq_mul_inv, one_mul]
    have hconst₀ : (∫ t in Iic (0 : ℝ), e₀ t) = k / s := by
      simp only [e₀, integral_const_mul, integral_exp_mul_complex_Iic hs₀, Complex.ofReal_zero,
        mul_zero, Complex.exp_zero, div_eq_mul_inv, one_mul]
    rw [hconst, hconst₀]
    rfl
  rw [hdecomp, hnegative]
  unfold continuedMellin
  change upperMellin θ s + (upperMellin θ' ((n : ℂ) - s) + k' / (s - n) - k / s) = _
  ring

/-- Reflect the negative logarithmic ray and retain the elementary poles from the
constant terms. -/
theorem thetaMellinReflection : ThetaMellinReflectionStatement := by
  intro n θ θ' k k' hθ hθ' h
  have h' (t : ℝ) : θ' t + k' = Complex.exp (-(n : ℂ) * t) * (θ (-t) + k) := by
    have hexp : Complex.exp (-(n : ℂ) * t) * Complex.exp (-(n : ℂ) * (-t : ℝ)) = 1 := by
      rw [← Complex.exp_add, ← Complex.exp_zero]
      congr 1
      push_cast
      ring
    rw [h (-t), neg_neg, ← mul_assoc, hexp, one_mul]
  refine ⟨meromorphic_continuedMellin n k k' hθ hθ', meromorphic_continuedMellin n k' k hθ' hθ,
    fun s hs => ⟨classical_mellin n k k' hθ hθ' h s hs, classical_mellin n k' k hθ' hθ h' s hs⟩,
    ?_⟩
  intro s
  unfold continuedMellin
  rw [sub_sub_cancel, sub_right_comm (n : ℂ) s (n : ℂ), sub_self, zero_sub,
    show (n : ℂ) - s = -(s - (n : ℂ)) from (neg_sub _ _).symm,
    div_neg, div_neg]
  ring

end Langlands.Global.ThetaMellin
