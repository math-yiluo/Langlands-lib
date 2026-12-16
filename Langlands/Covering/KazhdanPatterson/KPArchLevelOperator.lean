import Langlands.Covering.KazhdanPatterson.KPArchComplexSmoothing
import Langlands.TraceFormula.SymmetricIntegratedAction
import Langlands.Analysis.TraceClassIdealProof
import Langlands.Representation.Unitary.CompactProductOccurrenceProof

/-! # Smoothing operators at a fixed finite level -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 350000
namespace Langlands.KazhdanPatterson.KPArchRadial.IsScaledPowerFamily
open Langlands.Analysis Langlands.Analysis.OperatorIdeals Langlands.TraceFormula Langlands.Hecke
open _root_.MeasureTheory _root_.MeasureTheory.Measure
open scoped ComplexConjugate _root_.InnerProductSpace

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {μ : Measure G} [IsHaarMeasure μ] {F : ℕ → G → ℂ} {a : ℝ}
  (h : IsScaledPowerFamily μ F a)

include h in
theorem integrable (j : ℕ) : Integrable (F j) μ := by
  obtain ⟨ha,hc,hs,_,he⟩ := h
  obtain ⟨hc',hs'⟩ := positiveConvolutionPower_continuous_hasCompactSupport μ hc hs j
  have hi := hc'.integrable_of_hasCompactSupport (μ := μ) hs'
  rw [he] at hi
  have hne := pow_ne_zero j (Complex.ofReal_ne_zero.mpr ha.ne')
  simpa only [inv_smul_smul₀ hne] using hi.smul ((a : ℂ)^j)⁻¹

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (π : G →* (H →L[ℂ] H)) (hn : ∀ g x, ‖π g x‖ = ‖x‖)
  (hm : ∀ x, AEStronglyMeasurable (fun g => π g x) μ)

/-- Integrated action of a normalized power, starting with the initial factor at zero. -/
def integrated (j : ℕ) : H →L[ℂ] H :=
  integratedIsometricAction μ π hn hm (F j) (h.integrable j)

local notation "X" => h.integrated π hn hm

theorem integrated_mul (i j : ℕ) : X i * X j = (a : ℂ) • X (i+j+1) := by
  obtain ⟨hi,he⟩ := integratedActionConvolution G H μ π hn hm (F i) (F j)
    (h.integrable i) (h.integrable j)
  ext1 x
  have hy := congrArg (fun A : H →L[ℂ] H => A x) he
  simp only [integratedIsometricAction_apply] at hy
  change (∫ g, convolutionIntegral μ (F i) (F j) g • π g x ∂μ) = _ at hy
  change (X i * X j) x = (a : ℂ) • ∫ g, F (i+j+1) g • π g x ∂μ
  refine hy.symm.trans ?_
  rw [← integral_smul]
  apply integral_congr_ae
  filter_upwards with g
  rw [h.convolution, mul_smul]

theorem integrated_zero_symmetric [IsInvInvariant μ] : (X 0).IsSymmetric :=
  integratedIsometricAction_isSymmetric μ π hn hm (F 0) (h.integrable 0) h.2.2.2.1

omit [CompleteSpace H] in
private theorem symmetric_mul {A B : H →L[ℂ] H} (hA : A.IsSymmetric) (hB : B.IsSymmetric)
    (hc : Commute A B) : (A * B).IsSymmetric := by
  intro x y
  change ⟪A (B x), y⟫_ℂ = ⟪x, A (B y)⟫_ℂ
  rw [hA.apply_clm, hB.apply_clm]
  exact congrArg (inner ℂ x) (congrArg (fun T : H →L[ℂ] H => T y) hc.eq.symm)

theorem integrated_one_symmetric [IsInvInvariant μ] : (X 1).IsSymmetric := by
  have hs := h.integrated_zero_symmetric π hn hm
  have ht : (X 0 * X 0).IsSymmetric := symmetric_mul hs hs (Commute.refl _)
  have he : (a : ℂ)⁻¹ • (X 0 * X 0) = X 1 := by
    rw [h.integrated_mul, inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr h.1.ne')]
  rw [← he]
  exact ht.smul (c := (a : ℂ)⁻¹) (by simp)

variable (P : H →L[ℂ] H)

/-- The twofold smoothing at level `P`, normalized for comparison of the two families. -/
def levelOperator : H →L[ℂ] H := (a : ℂ)⁻¹ • (P * X 1)

local notation "T" => h.levelOperator π hn hm P

theorem levelOperator_traceClass (ht : IsTraceClass (P * X 1)) : IsTraceClass T :=
  isTraceClass_smul _ _ ht

theorem levelOperator_symmetric [IsInvInvariant μ] (hs : P.IsSymmetric)
    (hp : ∀ g, Commute P (π g)) : (T).IsSymmetric := by
  have hc : Commute P (X 1) := commute_integratedIsometricAction μ π hn hm _ _ P hp
  exact (symmetric_mul hs (h.integrated_one_symmetric π hn hm) hc).smul (c := (a : ℂ)⁻¹) (by simp)

theorem levelOperator_positive [IsInvInvariant μ] (hs : P.IsSymmetric) (he : P * P = P)
    (hp : ∀ g, Commute P (π g)) : (T).IsPositive := by
  have hc : Commute P (X 0) := commute_integratedIsometricAction μ π hn hm _ _ P hp
  let Q := (a : ℂ)⁻¹ • (P * X 0)
  have hQ : Q.IsSymmetric :=
    (symmetric_mul hs (h.integrated_zero_symmetric π hn hm) hc).smul (c := (a : ℂ)⁻¹) (by simp)
  have hsq : Q * Q = T := by
    unfold Q levelOperator
    rw [smul_mul_assoc, mul_smul_comm, ← mul_assoc, mul_assoc P _ P, ← hc.eq, ← mul_assoc, he,
      mul_assoc, h.integrated_mul, mul_smul_comm, inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr h.1.ne')]
  refine ⟨h.levelOperator_symmetric π hn hm P hs hp, fun x => ?_⟩
  rw [← hsq]
  change 0 ≤ (⟪Q (Q x), x⟫_ℂ).re
  rw [hQ.apply_clm]
  exact inner_self_nonneg (𝕜 := ℂ) (x := Q x)

theorem levelOperator_mapsTo (W : Submodule ℂ H) [CompleteSpace W]
    (hπ : ∀ g x, x ∈ W → π g x ∈ W) (hp : ∀ x, x ∈ W → P x ∈ W) (x : H) (hx : x ∈ W) :
    T x ∈ W := by
  apply W.smul_mem
  apply hp
  change (∫ g, F 1 g • π g x ∂μ) ∈ W
  rw [← Submodule.starProjection_eq_self_iff,
    ← W.starProjection.integral_comp_comm (isometricActionIntegrand_integrable μ π hn hm (F 1)
      (h.integrable 1) x)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun g =>
    Submodule.starProjection_eq_self_iff.mpr (W.smul_mem _ (hπ g x hx)))

/-- The same level operator works for every finite test fixed on the right by `P`. -/
theorem levelOperator_moment (hp : ∀ g, Commute P (π g)) (Y : H →L[ℂ] H)
    (hy : Y * P = Y) (k : ℕ) : ((a : ℂ) • Y) * T ^ (k+1) = Y * X (2*k+1) := by
  have ha := Complex.ofReal_ne_zero.mpr h.1.ne'
  induction k with
  | zero =>
    rw [pow_one, levelOperator, smul_mul_assoc, mul_smul_comm, smul_inv_smul₀ ha,
      ← mul_assoc, hy, mul_zero, zero_add]
  | succ k ih =>
    have hc : Commute P (X (2*k+1)) := commute_integratedIsometricAction μ π hn hm _ _ P hp
    rw [pow_succ, ← mul_assoc, ih, levelOperator, mul_smul_comm, ← mul_assoc,
      mul_assoc Y _ P, ← hc.eq, ← mul_assoc, hy, mul_assoc, h.integrated_mul,
      mul_smul_comm, inv_smul_smul₀ ha]
    rw [show 2 * k + 1 + 1 + 1 = 2 * (k+1) + 1 by omega]

end Langlands.KazhdanPatterson.KPArchRadial.IsScaledPowerFamily
