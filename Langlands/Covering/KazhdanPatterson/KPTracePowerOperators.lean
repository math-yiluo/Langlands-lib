import Langlands.Covering.KazhdanPatterson.KPTracePowerValues
import Langlands.Covering.KazhdanPatterson.KPArchLevelOperator
import Langlands.TraceFormula.LowerArchimedeanPositivityOperators

/-! # Uniform bounds and multiplicities for normalized archimedean powers -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
namespace Langlands.KazhdanPatterson

theorem KPTracePowerValues.mono {R S : ℝ} {u : ℕ → ℂ} {m : ℂ → ℕ}
    (h : KPTracePowerValues R u m) (hs : R ≤ S) : KPTracePowerValues S u m :=
  ⟨fun z hz => ⟨(h.1 z hz).1, (h.1 z hz).2.trans hs⟩, h.2⟩

namespace KPArchRadial.IsScaledPowerFamily
open Langlands.Analysis Langlands.Analysis.OperatorIdeals Langlands.TraceFormula
open _root_.MeasureTheory _root_.MeasureTheory.Measure

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {μ : Measure G} [IsHaarMeasure μ] {F : ℕ → G → ℂ} {a : ℝ}
  (h : IsScaledPowerFamily μ F a)

/-- An upper bound on the spectral radius, independent of the isometric representation. -/
def powerBound (_h : IsScaledPowerFamily μ F a) : ℝ :=
  ‖(a : ℂ)⁻¹‖ * ∫ g, ‖F 1 g‖ ∂μ

omit [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] [BorelSpace G] [IsHaarMeasure μ] in
theorem powerBound_nonneg : 0 ≤ h.powerBound :=
  mul_nonneg (norm_nonneg _) (integral_nonneg fun _ => norm_nonneg _)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (π : G →* (H →L[ℂ] H)) (hn : ∀ g x, ‖π g x‖ = ‖x‖)
  (hm : ∀ x, AEStronglyMeasurable (fun g => π g x) μ)

local notation "X" => h.integrated π hn hm
local notation "T" => h.levelOperator π hn hm 1

theorem norm_levelOperator_one : ‖T‖ ≤ h.powerBound := by
  rw [levelOperator, one_mul, norm_smul, powerBound]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply ContinuousLinearMap.opNorm_le_bound _ (integral_nonneg fun _ => norm_nonneg _)
  intro x
  rw [integrated, integratedIsometricAction_apply]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  simp only [norm_smul, hn, integral_mul_const]

variable [IsInvInvariant μ]

theorem integrated_one_ne_zero (h0 : X 0 ≠ 0) : X 1 ≠ 0 := by
  intro he
  apply h0
  apply eq_zero_of_star_mul_self_eq_zero
  rw [(h.integrated_zero_symmetric π hn hm).isSelfAdjoint.star_eq,
    h.integrated_mul, show 0 + 0 + 1 = (1 : ℕ) from rfl, he, smul_zero]

/-- Every odd-indexed test gives the same scalar times a power trace. The second
power detects whether the normalized operator vanishes. -/
theorem exists_powerValues (ht : IsTraceClass (X 1)) :
    ∃ (u : ℕ → ℂ) (m : ℂ → ℕ), KPTracePowerValues h.powerBound u m ∧
      (X 1 ≠ 0 → u 1 ≠ 0) ∧ ∀ k : ℕ, IsTraceClass (X (2*k+1)) ∧
        operatorTrace (X (2*k+1)) = (a : ℂ) * u k := by
  have ht' : IsTraceClass T := h.levelOperator_traceClass π hn hm 1 (by rwa [one_mul])
  have hs : (T).IsSymmetric := h.levelOperator_symmetric π hn hm 1
    (fun _ _ => rfl) (fun _ => Commute.one_left _)
  refine ⟨_, _, KPTracePowerValues.of_operator T ht' hs (h.norm_levelOperator_one π hn hm), ?_, ?_⟩
  · intro hne
    have hT : T ≠ 0 := by
      rw [levelOperator, one_mul]
      exact smul_ne_zero (inv_ne_zero (Complex.ofReal_ne_zero.mpr h.1.ne')) hne
    have htr := operatorTrace_star_mul_self_pow_ne_zero T ht' hT 0
    rw [hs.isSelfAdjoint.star_eq, pow_one, ← sq] at htr
    exact htr
  intro k
  have he := h.levelOperator_moment π hn hm 1 (fun _ => Commute.one_left _) 1 (one_mul _) k
  rw [smul_mul_assoc, one_mul, one_mul] at he
  have hk : IsTraceClass (T ^ (k+1)) := by
    rw [pow_succ]
    exact isTraceClass_postcomp _ _ ht'
  rw [← he]
  exact ⟨isTraceClass_smul _ _ hk, operatorTrace_smul _ _ hk⟩

end KPArchRadial.IsScaledPowerFamily
end Langlands.KazhdanPatterson
