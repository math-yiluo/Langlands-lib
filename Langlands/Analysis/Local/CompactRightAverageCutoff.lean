import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Basic

/-! # Restricting truncated integrals using the support of a right average -/

noncomputable section

namespace Langlands.QuotientIntegration

open Filter MeasureTheory Set

universe u v

variable {G : Type u} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  {H : Type v} [TopologicalSpace H] [MeasurableSpace H]

/-- If the right average is supported in a compact cutoff, a right-invariant
compact truncation can be intersected with that cutoff without changing the integral. -/
def RightAverageCutoffProperty (ν : Measure G) (μ : Measure H) : Prop :=
  ∀ (t : H → G), Continuous t →
    (∀ k, MeasurePreserving (fun g : G => g * t k) ν ν) →
    ∀ (f : G → ℂ), Continuous f →
    ∀ (C D : Set G), IsCompact C → IsCompact D →
      (∀ k, (fun g => g * t k) ⁻¹' C = C) →
      (∀ k, (fun g => g * t k) ⁻¹' D = D) →
      (∀ g ∉ D, (∫ k, f (g * t k) ∂μ) = 0) →
      (∫ g in C, f g ∂ν) = (∫ g in C ∩ D, f g ∂ν) ∧
        ‖∫ g in C, f g ∂ν‖ ≤ ∫ g in D, ‖f g‖ ∂ν

/-- If the right average is supported in a compact cutoff, a right-invariant
compact truncation can be intersected with that cutoff without changing the integral. -/
def CompactRightAverageCutoffStatement [IsTopologicalGroup G] [T2Space G] [BorelSpace G]
    [SecondCountableTopology G] [CompactSpace H] [T2Space H] [BorelSpace H]
    [SecondCountableTopology H] (ν : Measure G) [SFinite ν] [IsFiniteMeasureOnCompacts ν]
    (μ : Measure H) [IsProbabilityMeasure μ] : Prop :=
  ∀ (t : H → G), Continuous t →
    (∀ k, MeasurePreserving (fun g : G => g * t k) ν ν) →
    ∀ (f : G → ℂ), Continuous f →
    ∀ (C D : Set G), IsCompact C → IsCompact D →
      (∀ k, (fun g => g * t k) ⁻¹' C = C) →
      (∀ k, (fun g => g * t k) ⁻¹' D = D) →
      (∀ g ∉ D, (∫ k, f (g * t k) ∂μ) = 0) →
      (∫ g in C, f g ∂ν) = (∫ g in C ∩ D, f g ∂ν) ∧
        ‖∫ g in C, f g ∂ν‖ ≤ ∫ g in D, ‖f g‖ ∂ν

theorem compactRightAverageCutoff [IsTopologicalGroup G] [T2Space G] [BorelSpace G]
    [SecondCountableTopology G] [CompactSpace H] [T2Space H] [BorelSpace H] [SecondCountableTopology H]
    (ν : Measure G) [SFinite ν] [IsFiniteMeasureOnCompacts ν] (μ : Measure H) [IsProbabilityMeasure μ] :
    CompactRightAverageCutoffStatement ν μ := by
  intro t ht hPres f hf C D hC hD hCright hDright hSupport
  let F (p : G × H) := f (p.1 * t p.2)
  have hF : Continuous F := hf.comp (continuous_fst.mul (ht.comp continuous_snd))
  let avg (g : G) := ∫ k, F (g, k) ∂μ
  have hFubini (S : Set G) (hS : IsCompact S)
      (hSright : ∀ k, (fun g => g * t k) ⁻¹' S = S) :
      (∫ g in S, avg g ∂ν) = ∫ g in S, f g ∂ν := by
    let σ := ν.restrict S
    have : IsFiniteMeasure σ := isFiniteMeasure_restrict.mpr hS.measure_ne_top
    have hInt : Integrable F (σ.prod μ) := by
      have h := hF.continuousOn.integrableOn_compact (hS.prod isCompact_univ) (μ := ν.prod μ)
      rw [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ] at h
      exact h
    have hTranslate (k : H) : (∫ g, F (g, k) ∂σ) = ∫ g, f g ∂σ := by
      let e := Homeomorph.mulRight (t k)
      have h := (hPres k).setIntegral_preimage_emb e.toMeasurableEquiv.measurableEmbedding f S
      rw [hSright k] at h
      exact h
    change (∫ g, ∫ k, F (g, k) ∂μ ∂σ) = ∫ g, f g ∂σ
    rw [← integral_prod F hInt, integral_prod_symm F hInt]
    simp only [hTranslate, integral_const, probReal_univ, one_smul]
  have hCD : IsCompact (C ∩ D) := hC.inter_right hD.isClosed
  have hCDright (k : H) : (fun g => g * t k) ⁻¹' (C ∩ D) = C ∩ D := by
    rw [preimage_inter, hCright k, hDright k]
  have hEq : (∫ g in C, f g ∂ν) = ∫ g in C ∩ D, f g ∂ν := by
    rw [← hFubini C hC hCright, ← hFubini (C ∩ D) hCD hCDright,
      inter_comm C D, ← Measure.restrict_restrict hD.isClosed.measurableSet]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero
      (μ := ν.restrict C) (f := avg) (s := D) hSupport).symm
  refine ⟨hEq, ?_⟩
  rw [hEq]
  exact (norm_integral_le_integral_norm (μ := ν.restrict (C ∩ D)) f).trans
    (setIntegral_mono_set (hf.norm.continuousOn.integrableOn_compact hD)
      (Eventually.of_forall (fun g => norm_nonneg (f g))) (Eventually.of_forall inter_subset_right))

end Langlands.QuotientIntegration
