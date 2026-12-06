import Langlands.Shimura.PEL.HarrisArchimedeanCentralizerCompact
import Langlands.Shimura.PEL.HarrisFiniteVectorsNontrivial
import Langlands.Shimura.PEL.HarrisNormOneBumpTests
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! # Small conjugation-invariant bumps on the Harris norm-one group -/

noncomputable section

open Algebra NumberField Set
open scoped ContDiff Matrix.Norms.Elementwise TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 850000

namespace Langlands.Shimura.KottwitzReal

open AlgebraInvolution

universe u v w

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
local notation "B" => (ℝ ⊗[ℚ] A)
local notation "M" => ((E →+* ℝ) → Matrix (Fin n) (Fin n) ℂ)
local notation "K∞" => D.archimedeanCentralizer C
local notation "p" => (fun g : G₁ => pointMatrices D C g.val)
local notation "q" => (fun x : M => twistTraceForm D C ((D.realMatrixEquiv C).symm x))

private theorem contDiff_matrixTwistTraceForm : ContDiff ℝ ∞ q := by
  let e := (D.realMatrixEquiv C).symm.toLinearMap
  let τ := (D.realPositiveKottwitzHom C).val.twist
  let bil := ((LinearMap.mul ℝ B).compr₂ (regularTrace (A := A))).compl₁₂
    (τ.linear.comp e) e
  let L : M →L[ℝ] (M →L[ℝ] ℝ) :=
    (LinearMap.toContinuousLinearMap.toLinearMap.comp bil).toContinuousLinearMap
  exact L.contDiff.clm_apply contDiff_id

private theorem matrixTwistTraceForm_ge_norm_sq : ∃ a : ℝ, 0 < a ∧ ∀ x : M, a * ‖x‖ ^ 2 ≤ q x := by
  let : ProperSpace M := FiniteDimensional.proper ℝ M
  let : Module.Finite ℚ A := D.finite_rat
  let : Nontrivial B := nontrivial_realTensor D
  let : Nontrivial M := (D.realMatrixEquiv C).injective.nontrivial
  obtain ⟨y, hy, hmin⟩ := (isCompact_sphere (0 : M) 1).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr zero_le_one) (contDiff_matrixTwistTraceForm D C).continuous.continuousOn
  have hy₀ : y ≠ 0 := by
    intro h
    simp [h] at hy
  have ha : 0 < q y := twistTraceForm_pos D C
    (fun h => hy₀ ((D.realMatrixEquiv C).symm.injective (h.trans (map_zero _).symm)))
  refine ⟨q y, ha, fun x => ?_⟩
  by_cases hx : x = 0
  · simp [hx, twistTraceForm]
  have hxn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hx' : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : M) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg x)), inv_mul_cancel₀ hxn]
  have h := hmin hx'
  change q y ≤ twistTraceForm D C ((D.realMatrixEquiv C).symm (‖x‖⁻¹ • x)) at h
  rw [map_smul, twistTraceForm_smul] at h
  calc
    _ ≤ ((‖x‖⁻¹) ^ 2 * q x) * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_right h (sq_nonneg _)
    _ = _ := by field_simp

private theorem twistTraceForm_conj_normalized (k : K∞) (x : B) :
    twistTraceForm D C ((normalized σ k.val).val.realElement * x *
      ((normalized σ k.val).val⁻¹).realElement) = twistTraceForm D C x := by
  let l := normalized σ k.val
  let a := l.val.realElement
  let b := l.val⁻¹.realElement
  let τ := (D.realPositiveKottwitzHom C).val.twist
  have hab : a * b = 1 := Units.mul_inv l.val.1.1
  have hba : b * a = 1 := Units.inv_mul l.val.1.1
  have hl := normalized_mem_archimedeanCentralizer D C k.val k.property
  have hτa : τ a * a = 1 := by
    change (D.realPositiveKottwitzHom C).val.twist (l.val.1.1 : B) * (l.val.1.1 : B) = 1
    rw [twist_mul_self_of_mem D C l.val hl, multiplier_eq_one_of_mem D C l.val hl l.property,
      Units.val_one, _root_.map_one]
  have ha : τ a = b := by
    calc
      τ a = τ a * (a * b) := by rw [hab, mul_one]
      _ = b := by rw [← mul_assoc, hτa, one_mul]
  have hb : τ b = a := by rw [← ha, AlgebraInvolution.apply_apply]
  have htr (z t : B) : regularTrace (z * t) = regularTrace (t * z) := by
    simp only [regularTrace_apply, LinearMap.mulLeft_mul]
    exact LinearMap.trace_mul_comm ℝ (LinearMap.mulLeft ℝ z) (LinearMap.mulLeft ℝ t)
  change regularTrace (τ (a * x * b) * (a * x * b)) = regularTrace (τ x * x)
  calc
    _ = regularTrace (a * (τ x * ((b * a) * (x * b)))) := by
      simp only [AlgebraInvolution.apply_mul, ha, hb, mul_assoc]
    _ = regularTrace ((τ x * (x * b)) * a) := by rw [hba, one_mul, htr a]
    _ = _ := by rw [mul_assoc, mul_assoc x, hba, mul_one]

/-- Every identity neighborhood contains the support on the slice of a nonnegative,
ambient smooth bump equal to one at the identity and invariant under conjugation by
the normalized archimedean centralizer. -/
def HarrisNormOneConjugationBumpStatement : Prop :=
  ∀ U : Set G₁, IsOpen U → 1 ∈ U →
    ∃ φ : M → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ (∀ x, 0 ≤ φ x) ∧
      φ (p 1) = 1 ∧ Function.support (φ ∘ p) ⊆ U ∧
      ∀ (k : K∞) (g : G₁),
        φ (p (normalized σ k.val * g * (normalized σ k.val)⁻¹)) = φ (p g)

theorem harrisNormOneConjugationBump : HarrisNormOneConjugationBumpStatement D C := by
  intro U hU h1
  let : ProperSpace M := FiniteDimensional.proper ℝ M
  have hp := isClosedEmbedding_pointMatrices_normOne D C
  obtain ⟨O, hO, rfl⟩ := hp.isInducing.isOpen_iff.mp hU
  have hp1 : p 1 = (1 : M) := pointMatrices_one D C
  have hO1 : (1 : M) ∈ O := hp1 ▸ h1
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hO 1 hO1
  obtain ⟨a, ha, hbound⟩ := matrixTwistTraceForm_ge_norm_sq D C
  let β : ContDiffBump (0 : ℝ) :=
    { rIn := a * r ^ 2 / 2
      rOut := a * r ^ 2
      rIn_pos := by positivity
      rIn_lt_rOut := div_lt_self (by positivity) (by norm_num) }
  let φ (x : M) : ℝ := β (q (x - 1))
  have hs : Function.support φ ⊆ Metric.ball (1 : M) r := by
    intro x hx
    change q (x - 1) ∈ Function.support β at hx
    rw [β.support_eq, Metric.mem_ball, Real.dist_eq, sub_zero] at hx
    have hlt : a * ‖x - 1‖ ^ 2 < a * r ^ 2 :=
      (hbound (x - 1)).trans_lt ((le_abs_self _).trans_lt hx)
    have hsq := (mul_lt_mul_iff_right₀ ha).mp hlt
    rw [Metric.mem_ball, dist_eq_norm]
    nlinarith [norm_nonneg (x - 1)]
  refine ⟨φ, β.contDiff.comp ((contDiff_matrixTwistTraceForm D C).comp
    (contDiff_id.sub contDiff_const)), ?_, fun x => β.nonneg, ?_, ?_, ?_⟩
  · refine (isCompact_closedBall (1 : M) r).of_isClosed_subset (isClosed_tsupport φ) ?_
    exact closure_minimal (hs.trans Metric.ball_subset_closedBall) Metric.isClosed_closedBall
  · rw [hp1]
    have hzero : q (1 - 1) = 0 := by simp [twistTraceForm]
    change β (q (1 - 1)) = 1
    rw [hzero]
    exact β.one_of_mem_closedBall (Metric.mem_closedBall_self β.rIn_pos.le)
  · exact fun g hg => hball (hs hg)
  · intro k g
    let l := normalized σ k.val
    let e := D.realMatrixEquiv C
    have hsub : e.symm (p (l * g * l⁻¹) - 1) =
        l.val.realElement * (g.val.realElement - 1) * l.val⁻¹.realElement := by
      change e.symm (e ((l * g * l⁻¹).val.realElement) - 1) = _
      rw [map_sub, e.symm_apply_apply, _root_.map_one]
      change l.val.realElement * g.val.realElement * l.val⁻¹.realElement - 1 = _
      have hunit : l.val.realElement * l.val⁻¹.realElement = (1 : B) :=
        Units.mul_inv l.val.1.1
      rw [mul_sub, sub_mul, mul_one, hunit]
    change β (twistTraceForm D C (e.symm (p (l * g * l⁻¹) - 1))) =
      β (twistTraceForm D C (e.symm (p g - 1)))
    rw [hsub, twistTraceForm_conj_normalized D C k]
    congr 2
    change g.val.realElement - 1 = e.symm (e (g.val.realElement) - 1)
    rw [map_sub, _root_.map_one, e.symm_apply_apply]

end Langlands.Shimura.KottwitzReal
