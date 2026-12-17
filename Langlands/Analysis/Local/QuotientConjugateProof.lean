import Langlands.Analysis.Local.QuotientConjugate
import Langlands.Analysis.Local.QuotientCompatibleScaling
import Mathlib.Topology.Homeomorph.Quotient
import Mathlib.MeasureTheory.Group.Integral

/-! # Change of rational representative on a measured left quotient -/

namespace Langlands.QuotientIntegration

open MeasureTheory

/-- Left translation to the conjugate quotient preserves the compatible measure. -/
theorem conjugateMeasure : ConjugateMeasureStatement := by
  intro G _ _ _ _ _ _ H J hJ _ _ _ _ _ _ _ _ r e he dg _ dt _ dt' _ _ hdt ν hc
  have hconj (a : G) : a ∈ H ↔ r * a * r⁻¹ ∈ J := by
    constructor
    · intro ha
      exact (he ⟨a, ha⟩) ▸ (e ⟨a, ha⟩).property
    · intro ha
      let b : J := ⟨r * a * r⁻¹, ha⟩
      have hh := he (e.symm b)
      rw [e.apply_symm_apply] at hh
      have hb : a = (e.symm b).val := mul_left_cancel (mul_right_cancel hh)
      exact hb.symm ▸ (e.symm b).property
  let l := Homeomorph.mulLeft r
  let q : LeftQuotient H ≃ₜ LeftQuotient J :=
    Homeomorph.Quotient.congr l (by
      intro x y
      rw [QuotientGroup.rightRel_apply, QuotientGroup.rightRel_apply, hconj]
      change r * (y * x⁻¹) * r⁻¹ ∈ J ↔ r * y * (r * x)⁻¹ ∈ J
      simp only [mul_inv_rev, mul_assoc])
  have hq (g : G) : q (Quotient.mk _ g) = Quotient.mk _ (r * g) := rfl
  have havg (f : G → ℂ) (z : LeftQuotient H) :
      quotientAverage J dt' f (q z) = quotientAverage H dt (f ∘ l) z := by
    induction z using Quotient.inductionOn with
    | h x =>
      rw [hq, quotientAverage_mk, quotientAverage_mk]
      refine (MeasurePreserving.integral_comp' (f := e.toHomeomorph.toMeasurableEquiv)
        hdt (fun b : J => f (b.val * (r * x)))).symm.trans ?_
      congr 1
      funext a
      change f ((e a).val * (r * x)) = f (r * (a.val * x))
      simp [he, mul_assoc]
  have hmap : IsCompatible J dg dt' (Measure.map q ν) := by
    refine ⟨(Measure.map_ne_zero_iff q.continuous.measurable.aemeasurable).2 hc.nonzero,
      ?_, ?_, ?_, ?_⟩
    · have := hc.regular
      exact Measure.Regular.map q
    · intro g
      refine ⟨(rightTranslate J g).continuous.measurable, ?_⟩
      have hcomm : rightTranslate J g ∘ q = q ∘ rightTranslate H g := by
        funext z
        induction z using Quotient.inductionOn with
        | h x => simp only [Function.comp_apply, hq, rightTranslate_mk, mul_assoc]
      rw [Measure.map_map (rightTranslate J g).continuous.measurable q.continuous.measurable,
        hcomm, ← Measure.map_map q.continuous.measurable (rightTranslate H g).continuous.measurable,
        (hc.right_invariant g).map_eq]
    · intro f hf hfc
      apply (integrable_map_equiv q.toMeasurableEquiv _).2
      change Integrable (fun z => quotientAverage J dt' f (q z)) ν
      simp_rw [havg]
      exact hc.averaging_integrable (f ∘ l) (hf.comp l.continuous)
        (hfc.comp_isClosedEmbedding l.isClosedEmbedding)
    · intro f hf hfc
      calc
        _ = ∫ z, quotientAverage J dt' f (q z) ∂ν := integral_map_equiv q.toMeasurableEquiv _
        _ = ∫ z, quotientAverage H dt (f ∘ l) z ∂ν := by simp_rw [havg]
        _ = ∫ x, (f ∘ l) x ∂dg :=
          hc.integral_formula (f ∘ l) (hf.comp l.continuous)
            (hfc.comp_isClosedEmbedding l.isClosedEmbedding)
        _ = ∫ x, f x ∂dg := integral_mul_left_eq_self f r
  exact ⟨q, hq, hmap, fun _ hc' => ⟨q.continuous.measurable, IsCompatible.unique hJ hmap hc'⟩⟩

end Langlands.QuotientIntegration
