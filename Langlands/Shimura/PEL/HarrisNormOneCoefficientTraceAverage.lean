import Langlands.Analysis.TraceClassKernelDiagonalProof
import Langlands.Shimura.PEL.HarrisKottwitzRealTests

/-! # The trace as an integral of normalized inverse coefficients -/

noncomputable section

open Algebra NumberField MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

open Langlands.Analysis.OperatorIdeals

section TraceAverage

variable {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [MeasurableSpace J] {μ : Measure J}

private theorem traceClass_diagonal_of_coefficient_pairing
    (w : J → H) (d : ℝ) (hd : 0 < d)
    (hpair : ∀ x y : H, Integrable (fun g => ⟪⟪w g, x⟫_ℂ, ⟪w g, y⟫_ℂ⟫_ℂ) μ ∧
      (d : ℂ) * (∫ g, ⟪⟪w g, x⟫_ℂ, ⟪w g, y⟫_ℂ⟫_ℂ ∂μ) = ⟪x, y⟫_ℂ)
    (T : H →L[ℂ] H) (hT : IsTraceClass T) :
    Integrable (fun g => (d : ℂ) * ⟪w g, T (w g)⟫_ℂ) μ ∧
      (∫ g, (d : ℂ) * ⟪w g, T (w g)⟫_ℂ ∂μ) = operatorTrace T := by
  obtain ⟨ι, hι, a, b, ha, hb, hsum, htrace⟩ := exists_traceClass_expansion H T hT
  let _ := hι
  let F (i : ι) (g : J) : ℂ := (d : ℂ) * ⟪⟪w g, b i⟫_ℂ, ⟪w g, a i⟫_ℂ⟫_ℂ
  have hF (i : ι) : Integrable (F i) μ := ((hpair (b i) (a i)).1).const_mul (d : ℂ)
  have hsq (y : H) :
      Integrable (fun g => ‖⟪w g, y⟫_ℂ‖ ^ 2) μ ∧
      d * (∫ g, ‖⟪w g, y⟫_ℂ‖ ^ 2 ∂μ) = ‖y‖ ^ 2 := by
    obtain ⟨hi, hI⟩ := hpair y y
    refine ⟨?_, ?_⟩
    · simpa only [← norm_sq_eq_re_inner (𝕜 := ℂ)] using hi.re
    · have h := congrArg Complex.re hI
      change ((d : ℂ) * (∫ g, ⟪⟪w g, y⟫_ℂ, ⟪w g, y⟫_ℂ⟫_ℂ ∂μ)).re =
        (⟪y, y⟫_ℂ).re at h
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at h
      change d * RCLike.re (∫ g, ⟪⟪w g, y⟫_ℂ, ⟪w g, y⟫_ℂ⟫_ℂ ∂μ) =
        RCLike.re ⟪y, y⟫_ℂ at h
      rw [← integral_re hi] at h
      simpa only [← norm_sq_eq_re_inner (𝕜 := ℂ)] using h
  have hnorm (i : ι) : (∫ g, ‖F i g‖ ∂μ) ≤ (‖a i‖ ^ 2 + ‖b i‖ ^ 2) / 2 := by
    have hmajor : Integrable
        (fun g => d * KernelDiagonal.energy ⟪w g, a i⟫_ℂ ⟪w g, b i⟫_ℂ) μ :=
      (((hsq (a i)).1.add (hsq (b i)).1).div_const 2).const_mul d
    calc
      _ ≤ ∫ g, d * KernelDiagonal.energy ⟪w g, a i⟫_ℂ ⟪w g, b i⟫_ℂ ∂μ := by
        apply integral_mono (hF i).norm hmajor
        intro g
        change ‖(d : ℂ) * ⟪⟪w g, b i⟫_ℂ, ⟪w g, a i⟫_ℂ⟫_ℂ‖ ≤ _
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hd.le, RCLike.inner_apply]
        exact mul_le_mul_of_nonneg_left (KernelDiagonal.norm_mul_conj_le_energy _ _) hd.le
      _ = (‖a i‖ ^ 2 + ‖b i‖ ^ 2) / 2 := by
        simp only [KernelDiagonal.energy, integral_const_mul, integral_div,
          integral_add (hsq (a i)).1 (hsq (b i)).1]
        rw [← mul_div_assoc, mul_add, (hsq (a i)).2, (hsq (b i)).2]
  have hnormSum : Summable (fun i => ∫ g, ‖F i g‖ ∂μ) :=
    ((ha.add hb).div_const 2).of_nonneg_of_le
      (fun _ => integral_nonneg fun _ => norm_nonneg _) hnorm
  have hpoint (g : J) : (∑' i, F i g) = (d : ℂ) * ⟪w g, T (w g)⟫_ℂ := by
    have h := (innerSL ℂ (w g)).hasSum (hsum (w g))
    have h' := (ContinuousLinearMap.lsmul ℂ ℂ (d : ℂ)).hasSum h
    have hform (i : ι) :
        (ContinuousLinearMap.lsmul ℂ ℂ (d : ℂ)) ((innerSL ℂ (w g)) (⟪b i, w g⟫_ℂ • a i)) =
          F i g := by
      simp only [F, ContinuousLinearMap.lsmul_apply, smul_eq_mul, innerSL_apply_apply,
        inner_smul_right, RCLike.inner_apply, inner_conj_symm, mul_comm ⟪b i, w g⟫_ℂ]
    calc
      (∑' i, F i g) =
          ∑' i, (ContinuousLinearMap.lsmul ℂ ℂ (d : ℂ))
            ((innerSL ℂ (w g)) (⟪b i, w g⟫_ℂ • a i)) :=
        tsum_congr fun i => (hform i).symm
      _ = _ := h'.tsum_eq
  have hEq : (fun g => ∑' i, F i g) = fun g => (d : ℂ) * ⟪w g, T (w g)⟫_ℂ := funext hpoint
  have hFi (i : ι) : (∫ g, F i g ∂μ) = ⟪b i, a i⟫_ℂ := by
    simp only [F, integral_const_mul, (hpair (b i) (a i)).2]
  refine ⟨hEq ▸ KernelDiagonal.integrable_tsum_of_summable_integral_norm hF hnormSum, ?_⟩
  rw [← hEq, ← integral_tsum_of_summable_integral_norm hF hnormSum]
  simpa only [hFi] using htrace.tsum_eq

end TraceAverage

universe u v w h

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

/-- Integrating the conjugates of the normalized inverse coefficient against a test
first and then averaging over the conjugating element gives the operator trace. -/
def HarrisNormOneCoefficientTraceAverageStatement : Prop :=
  ∀ (μ : Measure G₁) (P : RealRepresentation.{u,v,w,h} D C) (v : P.Space) (d : ℝ),
    P.IsUnitaryOnNormOne → 0 < d →
    let a := fun (x : P.Space) (g : G₁) => ⟪v, P.action g.val⁻¹ x⟫_ℂ
    (∀ x y, Integrable (fun g => ⟪a x g, a y g⟫_ℂ) μ ∧
      (d : ℂ) * (∫ g, ⟪a x g, a y g⟫_ℂ ∂μ) = ⟪x, y⟫_ℂ) →
    ∀ (f : G → ℂ) (c : ℂ), P.HasTrace μ f c →
    let b := fun (g : G₁) => (d : ℂ) * a v g
    let k := fun (x y : G₁) => f y.val * b (x⁻¹ * y⁻¹ * x)
    (∀ x, Integrable (k x) μ) ∧ Integrable (fun x => ∫ y, k x y ∂μ) μ ∧
      (∫ x, ∫ y, k x y ∂μ ∂μ) = c

set_option maxHeartbeats 800000 in
theorem harrisNormOneCoefficientTraceAverage :
    HarrisNormOneCoefficientTraceAverageStatement.{u,v,w,h} D C := by
  intro μ P v d hunit hd a hpair f c hf b k
  obtain ⟨T, hT, htr, hTf⟩ := hf
  let π := P.action.comp (normOne σ).subtype
  let w (x : G₁) : P.Space := π x v
  have hinv (x : G₁) (z : P.Space) : π x (π x⁻¹ z) = z := by
    change (π x * π x⁻¹) z = z
    rw [← map_mul, mul_inv_cancel, map_one]
    rfl
  have ha (x : G₁) (z : P.Space) : a z x = ⟪w x, z⟫_ℂ := by
    change ⟪v, π x⁻¹ z⟫_ℂ = ⟪π x v, z⟫_ℂ
    rw [← hunit x v (π x⁻¹ z)]
    exact congrArg (fun y => ⟪π x v, y⟫_ℂ) (hinv x z)
  have hk (x y : G₁) : k x y = (d : ℂ) * ⟪w x, f y.val • π y (w x)⟫_ℂ := by
    change f y.val * ((d : ℂ) * ⟪v, π (x⁻¹ * y⁻¹ * x)⁻¹ v⟫_ℂ) = _
    have hconj : π (x⁻¹ * y⁻¹ * x)⁻¹ v = π x⁻¹ (π y (π x v)) := by
      simp only [mul_inv_rev, inv_inv, map_mul, mul_apply_eq_comp]
    rw [hconj, ← hunit x v (π x⁻¹ (π y (π x v)))]
    change f y.val * ((d : ℂ) * ⟪π x v, π x (π x⁻¹ (π y (π x v)))⟫_ℂ) = _
    rw [hinv, inner_smul_right]
    ring
  have hlin (x : G₁) := (innerSL ℂ (w x)).integral_comp_comm (hTf (w x)).1
  have hki (x : G₁) : Integrable (k x) μ := by
    rw [funext (hk x)]
    exact ((innerSL ℂ (w x)).integrable_comp (hTf (w x)).1).const_mul (d : ℂ)
  have hkd (x : G₁) : (∫ y, k x y ∂μ) = (d : ℂ) * ⟪w x, T (w x)⟫_ℂ := by
    simp only [hk, integral_const_mul]
    rw [(hTf (w x)).2]
    exact congrArg (fun z : ℂ => (d : ℂ) * z) (hlin x)
  obtain ⟨hi, ht⟩ := traceClass_diagonal_of_coefficient_pairing w d hd
    (fun x y => by simpa only [ha] using hpair x y) T hT
  exact ⟨hki, (funext hkd).symm ▸ hi, (funext hkd).symm ▸ ht.trans htr⟩

end Langlands.Shimura.KottwitzReal
