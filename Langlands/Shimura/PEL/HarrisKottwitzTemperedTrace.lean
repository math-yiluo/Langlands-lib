import Langlands.Shimura.PEL.HarrisKottwitzPacketAverage
import Langlands.Shimura.PEL.HarrisKottwitzRepresentationEquivalence
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-! # The trace of the Harris packet average on tempered representations -/

noncomputable section

open Algebra NumberField MeasureTheory
open Langlands.Analysis.OperatorIdeals
open scoped Classical ENNReal InnerProductSpace BigOperators

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1000000

namespace Langlands.Shimura.KottwitzReal

private theorem memLp_of_memLp_two_of_bounded {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f : X → ℂ} (h₂ : MemLp f 2 μ) (b : ℝ)
    (hb : ∀ x, ‖f x‖ ≤ b) {p : ℝ} (hp : 2 < p) : MemLp f (ENNReal.ofReal p) μ := by
  have hp0 : 0 < p := by linarith
  have h₂int : (∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ) < ∞ := by
    simpa using lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top (p := (2 : ℝ≥0∞))
      (by norm_num) (by norm_num) h₂.eLpNorm_lt_top
  let c := (ENNReal.ofReal b) ^ (p - 2)
  have hp₂ : 0 ≤ p - 2 := sub_nonneg.mpr hp.le
  have hc : c < ∞ := ENNReal.rpow_lt_top_of_nonneg hp₂ ENNReal.ofReal_ne_top
  refine (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top
    (ENNReal.ofReal_ne_zero_iff.mpr hp0) ENNReal.ofReal_ne_top h₂.aestronglyMeasurable).mpr ?_
  rw [ENNReal.toReal_ofReal hp0.le]
  calc
    (∫⁻ x, ‖f x‖ₑ ^ p ∂μ) ≤ ∫⁻ x, c * ‖f x‖ₑ ^ (2 : ℝ) ∂μ := by
      apply lintegral_mono
      intro x
      have hx : ‖f x‖ₑ ≤ ENNReal.ofReal b := by
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (hb x)
      calc
        ‖f x‖ₑ ^ p = ‖f x‖ₑ ^ (p - 2) * ‖f x‖ₑ ^ (2 : ℝ) := by
          rw [← ENNReal.rpow_add_of_nonneg (p - 2) 2 hp₂ (by norm_num), sub_add_cancel]
        _ ≤ _ := mul_le_mul' (ENNReal.rpow_le_rpow hx hp₂) le_rfl
    _ < ∞ := by
      rw [lintegral_const_mul' c _ hc.ne]
      exact ENNReal.mul_lt_top hc h₂int

universe u v w a h

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => ↥(normOne σ)

/-- The matrix coefficients of a discrete series are bounded on the
norm-one group by unitarity, so square integrability implies temperance. -/
theorem RealRepresentation.isTempered_of_isDiscreteSeries (P : RealRepresentation.{u,v,w,h} D C) {μ : Measure G₁}
    (hP : P.IsDiscreteSeries μ) : P.IsTempered μ := by
  refine ⟨hP.1, fun p hp x y => ?_⟩
  refine memLp_of_memLp_two_of_bounded (hP.2 x y)
    (‖(x : P.Space)‖ * ‖(y : P.Space)‖) ?_ hp
  intro g
  have hy : ‖P.action g.val (y : P.Space)‖ = ‖(y : P.Space)‖ := by
    have he := congrArg Complex.re (hP.1 g (y : P.Space) (y : P.Space))
    simp only [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
      Complex.ofReal_re] at he
    simpa only [abs_of_nonneg (norm_nonneg _)] using (sq_eq_sq_iff_abs_eq_abs _ _).mp he
  calc
    ‖⟪(x : P.Space), P.action g.val (y : P.Space)⟫_ℂ‖ ≤
        ‖(x : P.Space)‖ * ‖P.action g.val (y : P.Space)‖ := norm_inner_le_norm _ _
    _ = _ := by rw [hy]

variable {D C} in
/-- The trace value attached to an integrated test action is unique. -/
theorem RealRepresentation.hasTrace_unique {P : RealRepresentation.{u,v,w,h} D C} {μ : Measure G₁} {f : G → ℂ} {z z' : ℂ}
    (h : P.HasTrace μ f z) (h' : P.HasTrace μ f z') : z = z' := by
  obtain ⟨T, _, ht, hx⟩ := h
  obtain ⟨S, _, hs, hy⟩ := h'
  have he : T = S := ContinuousLinearMap.ext fun x => (hx x).2.trans (hy x).2.symm
  exact ht.symm.trans ((congrArg operatorTrace he).trans hs)

variable {L : Type} [Field L] [Algebra ℚ L] [Algebra L ℂ]
  {W : Type a} [AddCommGroup W] [Module L W]
  (ρ : (D.rationalInvolution.baseChange L).AlgebraicRepresentation W)

/-- The signed delta traces determine the packet-average trace on the
entire tempered spectrum with the prescribed central character. -/
theorem hasTrace_packetAverage_of_tempered {μ : Measure G₁} {χ : Subgroup.center G →* ℂˣ}
    {m : ℕ} (packet : Fin m → RealRepresentation.{u,v,w,h} D C) (f : Fin m → TestFunction σ χ)
    (hpair : Pairwise fun i j => ¬ (packet i).IsEquivalent (packet j))
    (hf : ∀ i, HasSignedPseudoCoefficientTraces D C ρ μ (packet i) (f i))
    (P : RealRepresentation.{u,v,w,h} D C) (hχ : HasCentralCharacter σ P.linearAction χ⁻¹) (hP : P.IsTempered μ) :
    P.HasTrace μ (packetAverage D f)
      (if ∃ i, P.IsEquivalent (packet i) then (-1 : ℂ) ^ (n - 1) / (m : ℂ) else 0) := by
  let z (i : Fin m) : ℂ := if P.IsEquivalent (packet i) then (-1 : ℂ) ^ (n - 1) else 0
  have hz (i : Fin m) : P.HasTrace μ (f i).toFun (z i) := (hf i).1 P hχ hP
  have havg := hasTrace_packetAverage D C P μ f z hz
  have he : (m : ℂ)⁻¹ * (∑ i, z i) =
      (if ∃ i, P.IsEquivalent (packet i) then (-1 : ℂ) ^ (n - 1) / (m : ℂ) else 0) := by
    by_cases h : ∃ i, P.IsEquivalent (packet i)
    · rw [if_pos h]
      obtain ⟨i, hi⟩ := h
      rw [Finset.sum_eq_single i]
      · rw [show z i = (-1 : ℂ) ^ (n - 1) from if_pos hi, div_eq_mul_inv, mul_comm]
      · intro j _ hj
        exact if_neg (fun h => hpair hj (h.symm.trans hi))
      · exact fun h => (h (Finset.mem_univ _)).elim
    · rw [if_neg h]
      have hz0 : ∀ j, z j = 0 := fun j => if_neg (fun hj => h ⟨j, hj⟩)
      simp only [hz0, Finset.sum_const_zero, mul_zero]
  rwa [he] at havg

/-- Every Harris discrete series is tempered in the same Haar normalization. -/
def HarrisKottwitzDiscreteSeriesTemperedStatement : Prop :=
  ∀ (P : RealRepresentation.{u,v,w,h} D C) (μ : Measure G₁), P.IsDiscreteSeries μ → P.IsTempered μ

theorem harrisKottwitzDiscreteSeriesTempered : HarrisKottwitzDiscreteSeriesTemperedStatement.{u,v,w,h} D C :=
  fun P _ h => RealRepresentation.isTempered_of_isDiscreteSeries D C P h

end Langlands.Shimura.KottwitzReal
