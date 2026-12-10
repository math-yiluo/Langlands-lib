import Langlands.Covering.KazhdanPatterson.KPSimpleSelectedEulerIntegral
import Langlands.Covering.KazhdanPatterson.KPEisensteinFlatHolomorphy
import Langlands.Covering.KazhdanPatterson.KPSimpleDivisorContinuation

/-! # Holomorphy of the selected Euler-normalized integral -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter _root_.MeasureTheory Set Metric
open Langlands.Analysis.SeveralComplex Langlands.Global Langlands.GeneralLinear
open Langlands.Covering.GenuineAutomorphic
open Langlands.Global.PrimitiveAdelicHeight
open Langlands.Global.RankinSelbergGlobal.RectangleTate
open scoped Classical NNReal

attribute [local instance] trivialCoefficientAction completionMeasurableSpace completionBorelSpace
  completionSecondCountable

private theorem differentiableOn_integral_exp_realSlope {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (c : X → ℝ) (f : X → ℂ)
    (hInt : ∀ z : ℂ, 0 < z.re → Integrable (fun x => Complex.exp ((c x : ℂ) * z) * f x) μ) :
    DifferentiableOn ℂ (fun z : ℂ => ∫ x, Complex.exp ((c x : ℂ) * z) * f x ∂μ)
      {z : ℂ | 0 < z.re} := by
  let G (z : ℂ) (x : X) := Complex.exp ((c x : ℂ) * z) * f x
  let W := {s : Fin 1 → ℂ | 0 < (s 0).re}
  have hNorm (z : ℂ) (x : X) : ‖G z x‖ = Real.exp (c x * z.re) * ‖f x‖ := by
    simp [G, Complex.norm_exp, Complex.mul_re]
  have hDiff : DifferentiableOn ℂ (fun s : Fin 1 → ℂ => ∫ x, G (s 0) x ∂μ) W := by
    refine differentiableOn_integral_of_locally_integrable_bound μ (fun s x => G (s 0) x)
      (fun x => ?_) ?_
    · exact (Complex.differentiable_exp.comp ((differentiable_apply 0).const_mul _)).mul_const _
    intro s₀ hs₀
    have hs₀pos : 0 < (s₀ 0).re := hs₀
    let δ := (s₀ 0).re / 2
    let lo : ℂ := ((s₀ 0).re - δ : ℝ)
    let hi : ℂ := ((s₀ 0).re + δ : ℝ)
    have hδ : 0 < δ := half_pos hs₀pos
    have hlo : 0 < lo.re := by simp only [lo, Complex.ofReal_re, δ]; linarith
    have hhi : 0 < hi.re := by simp only [hi, Complex.ofReal_re, δ]; linarith
    refine ⟨δ, hδ, fun x => ‖G lo x‖ + ‖G hi x‖, ((hInt lo hlo).norm.add (hInt hi hhi).norm), ?_⟩
    intro s hs
    obtain ⟨hl, hh⟩ := abs_le.mp (abs_re_sub_le_of_mem_ball hs 0)
    have hl' : lo.re ≤ (s 0).re := by simp only [lo, Complex.ofReal_re]; linarith
    have hh' : (s 0).re ≤ hi.re := by simp only [hi, Complex.ofReal_re]; linarith
    refine ⟨(hInt (s 0) (hlo.trans_le hl')).aestronglyMeasurable, fun x => ?_⟩
    by_cases hc : 0 ≤ c x
    · have h : ‖G (s 0) x‖ ≤ ‖G hi x‖ := by
        rw [hNorm, hNorm]
        exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hh' hc))
          (norm_nonneg _)
      exact h.trans (le_add_of_nonneg_left (norm_nonneg _))
    · have h : ‖G (s 0) x‖ ≤ ‖G lo x‖ := by
        rw [hNorm, hNorm]
        exact mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hl' (le_of_not_ge hc))) (norm_nonneg _)
      exact h.trans (le_add_of_nonneg_right (norm_nonneg _))
  let C (z : ℂ) (_ : Fin 1) := z
  have hC : Differentiable ℂ C := differentiable_pi.mpr fun _ => differentiable_id
  exact hDiff.comp hC.differentiableOn (fun _ hz => hz)

universe u

variable {K A : Type u} [Field K] [NumberField K] [CommGroup A] {n r : ℕ} [NeZero n]
  (D : RestrictedProductCocycleData
    (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
      (kpNumberFieldTamePlaces (K := K) n) r) A)
  {i j : Fin r} (hne : i ≠ j) (S : Finset (FinitePlace K))
  (ν : ∀ v : S, Measure (FiniteCompletion K v.1))

local notation "E" => D.cocycle.Extension
local notation "p" => kpNumberFieldAdelicProjection D
local notation "μ" => Measure.pi (kpSelectedProductHaar S ν)

/-- The selected Euler multiplier times the simple product integral on the flat line. -/
def kpSimpleSelectedEulerValue (f : E → ℂ) (g : E) (z : ℂ) : ℂ :=
  kpSelectedEulerProductRatio S z * ∫ x, kpSimpleSelectedProductIntegrand D hne S
    (flatBorelFamily p f (kpSimpleDivisorParameter n z)) g x ∂μ

/-- Absolute integrability on the right half-plane suffices for holomorphy
of the selected Euler-normalized simple integral along the flat line. -/
def KPSimpleSelectedEulerHolomorphyStatement : Prop :=
  ∀ (f : E → ℂ) (g : E),
    (∀ z : ℂ, 0 < z.re → Integrable (kpSimpleSelectedProductIntegrand D hne S
      (flatBorelFamily p f (kpSimpleDivisorParameter n z)) g) μ) →
    DifferentiableOn ℂ (kpSimpleSelectedEulerValue D hne S ν f g) {z : ℂ | 0 < z.re}

theorem kpSimpleSelectedEulerHolomorphy : KPSimpleSelectedEulerHolomorphyStatement D hne S ν := by
  intro f g hInt
  let e (x : ∀ k : KPSelectedProductIndex S, KPSelectedProductCompletion S k) :=
    kpSimpleSelectedBruhatRemainder D hne (kpSelectedCoverPlaces S) ∅
      (kpSelectedProductToCover S x) * g
  let c x := ∑ k : Fin r,
    Real.log (((iwasawaNorm K r k (p (e x)) : ℝ≥0ˣ) : ℝ≥0) : ℝ) * (-(k.val : ℝ) / (n : ℝ))
  have hEq (z : ℂ) (x : ∀ k : KPSelectedProductIndex S, KPSelectedProductCompletion S k) :
      kpSimpleSelectedProductIntegrand D hne S (flatBorelFamily p f (kpSimpleDivisorParameter n z))
          g x = Complex.exp ((c x : ℂ) * z) * f (e x) := by
    simp only [kpSimpleSelectedProductIntegrand, flatBorelFamily_eq_borelIwasawaHeightCharacter,
      borelIwasawaHeightCharacter, kpSimpleDivisorParameter]
    congr 2
    push_cast [c]
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm
  have hExpInt (z : ℂ) (hz : 0 < z.re) := (hInt z hz).congr (Eventually.of_forall (hEq z))
  change DifferentiableOn ℂ (fun z => kpSelectedEulerProductRatio S z * ∫ x,
    kpSimpleSelectedProductIntegrand D hne S (flatBorelFamily p f (kpSimpleDivisorParameter n z))
      g x ∂μ) {z : ℂ | 0 < z.re}
  simp_rw [hEq]
  exact (differentiableOn_kpSelectedEulerProductRatio S).mul
    (differentiableOn_integral_exp_realSlope μ c (f ∘ e) hExpInt)

end Langlands.KazhdanPatterson
