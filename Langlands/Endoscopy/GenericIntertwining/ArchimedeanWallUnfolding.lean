import Langlands.Analysis.Local.QuotientNormalizingFunction
import Langlands.Analysis.Local.InvolutiveHaarCharacter
import Mathlib.MeasureTheory.Integral.Prod

/-! # Comparing opposite integration charts by an involution -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall

open MeasureTheory MeasureTheory.Measure Langlands.QuotientIntegration
open scoped ENNReal

universe u v

variable {S : Type u} [Group S] [TopologicalSpace S] [IsTopologicalGroup S]
  [LocallyCompactSpace S] [T2Space S] [SecondCountableTopology S]
  [MeasurableSpace S] [BorelSpace S]
  {H : Subgroup S} [MeasurableSpace H] [BorelSpace H]
  {X : Type v} [MeasurableSpace X]

/-- The product measure obtained by adjoining left translation by the common
Levi is Haar. Its absolute scale is immaterial for comparing the two charts. -/
def LeviChart (H : Subgroup S) [MeasurableSpace H] (ν : Measure H) (μ : Measure X)
    (s : X → S) : Prop :=
  Measurable s ∧ IsHaarMeasure ((μ.prod ν).map (fun p : X × H => (p.2 : S) * s p.1))

private theorem preserves (θ : S ≃ₜ* S) (hθ : Function.Involutive θ)
    (m : Measure S) [IsHaarMeasure m] : MeasurePreserving θ m m := by
  have hc := Langlands.RankinSelberg.TwoBlockFirstBlockLaurent.mulEquivHaarChar_eq_one_of_involutive
    θ hθ
  refine ⟨θ.continuous.measurable, ?_⟩
  simpa only [hc, one_smul] using mulEquivHaarChar_smul_map m θ

private theorem normalizing_comp (hH : IsClosed (H : Set S)) (ν : Measure H) [IsHaarMeasure ν]
    (θ : S ≃ₜ* S) (hθ : Function.Involutive θ) (hsub : ∀ h : H, θ h ∈ H)
    {ρ : S → ℝ≥0∞} (hr : IsNormalizingFunction H ν ρ) :
    IsNormalizingFunction H ν (ρ ∘ θ) := by
  have : LocallyCompactSpace H := hH.isClosedEmbedding_subtypeVal.locallyCompactSpace
  have : SecondCountableTopology H := inferInstanceAs (SecondCountableTopology (H : Set S))
  let e : H → H := fun h => ⟨θ h, hsub h⟩
  have hi : Function.Involutive e := fun h => Subtype.ext (hθ (h : S))
  have he : Continuous e := (θ.continuous.comp continuous_subtype_val).subtype_mk hsub
  let r : H ≃ₜ* H := {
    toFun := e
    invFun := e
    left_inv := hi
    right_inv := hi
    map_mul' := fun a b => Subtype.ext (map_mul θ (a : S) (b : S))
    continuous_toFun := he
    continuous_invFun := he }
  refine ⟨hr.measurable.comp θ.continuous.measurable, fun g => ?_⟩
  have hm : Measurable (fun h : H => ρ ((h : S) * θ g)) :=
    hr.measurable.comp (continuous_subtype_val.mul continuous_const).measurable
  simp only [Function.comp_apply, map_mul]
  exact ((preserves r hi ν).lintegral_comp hm).trans (hr.lintegral_eq_one (θ g))

namespace LeviChart

variable {ν : Measure H} [IsHaarMeasure ν] [IsMulRightInvariant ν]
  {μ : Measure X} {s : X → S}

omit [LocallyCompactSpace S] [T2Space S] [ν.IsHaarMeasure] [ν.IsMulRightInvariant] in
private theorem unfold_lintegral [SFinite ν] (h : LeviChart H ν μ s) {ρ f : S → ℝ≥0∞}
    (hr : IsNormalizingFunction H ν ρ) (hf : Measurable f)
    (hinv : ∀ h : H, ∀ g, f ((h : S) * g) = f g) :
    (∫⁻ g, f g * ρ g ∂(μ.prod ν).map (fun p : X × H => (p.2 : S) * s p.1)) =
      ∫⁻ x, f (s x) ∂μ := by
  have hm : Measurable (fun p : X × H => (p.2 : S) * s p.1) :=
    (continuous_subtype_val.measurable.comp measurable_snd).mul (h.1.comp measurable_fst)
  have hm' : Measurable (fun g => f g * ρ g) := hf.mul hr.measurable
  rw [lintegral_map hm' hm, lintegral_prod _]
  swap
  · exact (hm'.comp hm).aemeasurable
  refine lintegral_congr fun x => ?_
  simp only [hinv]
  have hρ : Measurable (fun b : H => ρ ((b : S) * s x)) :=
    hr.measurable.comp (continuous_subtype_val.mul continuous_const).measurable
  rw [lintegral_const_mul _ hρ, hr.lintegral_eq_one, mul_one]

theorem lintegral_eq (h : LeviChart H ν μ s) (hH : IsClosed (H : Set S))
    (θ : S ≃ₜ* S) (hθ : Function.Involutive θ) (hsub : ∀ h : H, θ h ∈ H)
    {f : S → ℝ≥0∞} (hf : Measurable f) (hinv : ∀ h : H, ∀ g, f ((h : S) * g) = f g) :
    (∫⁻ x, f (θ (s x)) ∂μ) = ∫⁻ x, f (s x) ∂μ := by
  obtain ⟨ρ, _, hr, _⟩ := exists_continuous_isNormalizingFunction H hH ν
  let m := (μ.prod ν).map (fun p : X × H => (p.2 : S) * s p.1)
  have : IsHaarMeasure m := h.2
  have : LocallyCompactSpace H := hH.isClosedEmbedding_subtypeVal.locallyCompactSpace
  have : SecondCountableTopology H := inferInstanceAs (SecondCountableTopology (H : Set S))
  have ht : ∀ h : H, ∀ g, (f ∘ θ) ((h : S) * g) = (f ∘ θ) g := by
    intro b g
    simp only [Function.comp_apply, map_mul]
    exact hinv ⟨θ b, hsub b⟩ (θ g)
  exact (h.unfold_lintegral (normalizing_comp hH ν θ hθ hsub hr)
    (hf.comp θ.continuous.measurable) ht).symm.trans
    (((preserves θ hθ m).lintegral_comp (hf.mul hr.measurable)).trans
      (h.unfold_lintegral hr hf hinv))

theorem map_eq (h : LeviChart H ν μ s) (hH : IsClosed (H : Set S))
    (θ : S ≃ₜ* S) (hθ : Function.Involutive θ) (hsub : ∀ h : H, θ h ∈ H)
    {E : Type*} [MeasurableSpace E] {f : S → E} (hf : Measurable f)
    (hinv : ∀ h : H, ∀ g, f ((h : S) * g) = f g) :
    μ.map (fun x => f (θ (s x))) = μ.map (fun x => f (s x)) := by
  ext A hA
  have hl : Measurable (fun x => f (θ (s x))) := hf.comp (θ.continuous.measurable.comp h.1)
  have hr : Measurable (fun x => f (s x)) := hf.comp h.1
  rw [Measure.map_apply hl hA, Measure.map_apply hr hA,
    ← lintegral_indicator_one (hA.preimage hl), ← lintegral_indicator_one (hA.preimage hr)]
  exact h.lintegral_eq hH θ hθ hsub (f := fun g => A.indicator 1 (f g))
    ((measurable_one.indicator hA).comp hf) (fun b g => by rw [hinv])

theorem integral_eq (h : LeviChart H ν μ s) (hH : IsClosed (H : Set S))
    (θ : S ≃ₜ* S) (hθ : Function.Involutive θ) (hsub : ∀ h : H, θ h ∈ H)
    {f : S → ℂ} (hf : Measurable f) (hinv : ∀ h : H, ∀ g, f ((h : S) * g) = f g) :
    (∫ x, f (θ (s x)) ∂μ) = ∫ x, f (s x) ∂μ := by
  have he := congrArg (fun m : Measure ℂ => ∫ z, z ∂m) (h.map_eq hH θ hθ hsub hf hinv)
  have hid : Measurable (fun z : ℂ => z) := measurable_id
  exact (integral_map (hf.comp (θ.continuous.measurable.comp h.1)).aemeasurable
    hid.aestronglyMeasurable).symm.trans
      (he.trans (integral_map (hf.comp h.1).aemeasurable hid.aestronglyMeasurable))

end LeviChart

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall
