import Langlands.Covering.KazhdanPatterson.KPSelectedPlaceHaar

/-! # Selected-place Haar measure in a finite family of root coordinates -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open NumberField hiding FinitePlace InfinitePlace
open MeasureTheory Set
open Langlands.Global Langlands.Global.AdelicCoordinateExhaustion
open Langlands.Covering.GenuineAutomorphic
open Langlands.Global.RankinSelbergGlobal.RectangleTate
open Langlands.LocalFactor.Archimedean
open scoped Classical ENNReal NNReal

attribute [local instance] completionMeasurableSpace completionBorelSpace completionSecondCountable
  completionLocallyCompact

universe u v

variable {K : Type u} [Field K] [NumberField K] {S : Finset (FinitePlace K)}

private local instance : MeasurableSpace (Adeles K) := borel _
private local instance : BorelSpace (Adeles K) := ⟨rfl⟩

/-- In a finite family of root coordinates the pushforward of the restricted adelic product
measure is the selected local product measure scaled by one inverse covolume per root. -/
def KPSelectedPlaceProductHaarStatement (ι : Type v) [Fintype ι] (μ : Measure (Adeles K))
    (ν : ∀ w : S, Measure (FiniteCompletion K w.1)) [∀ w, (ν w).IsAddHaarMeasure] : Prop :=
  IsCovolumeOneAdeleHaar μ →
  (∀ w, ν w (w.1.adicCompletionIntegers K) = 1) →
  ((Measure.pi fun _ : ι => μ).restrict (integralOutside ι S)).map
    (fun y i => kpSelectedPlaceCoordinates S (y i)) =
  ((ENNReal.ofReal (kpSelectedPlaceCovolume K))⁻¹ ^ Fintype.card ι) •
    Measure.pi (fun _ : ι => kpSelectedPlaceMeasure ν)

/-- The selected-place comparison for one adelic entry extends to any finite family. -/
theorem kpMapSelectedPlaceProductHaar (ι : Type v) [Fintype ι] (μ : Measure (Adeles K))
    (ν : ∀ w : S, Measure (FiniteCompletion K w.1)) [∀ w, (ν w).IsAddHaarMeasure] :
    KPSelectedPlaceProductHaarStatement ι μ ν := by
  intro hμ hν
  let : SecondCountableTopology (Adeles K) := adeles_secondCountableTopology K
  let : LocallyCompactSpace (Adeles K) := adeles_locallyCompactSpace K
  let : μ.IsAddHaarMeasure := hμ.1
  let T : Set (Adeles K) := {a | ∀ w ∉ S, finiteProjection K w a ∈ w.adicCompletionIntegers K}
  let c : ℝ≥0∞ := (ENNReal.ofReal (kpSelectedPlaceCovolume K))⁻¹
  let M := kpSelectedPlaceMeasure ν
  let e := MeasurableEquiv.funUnique (PUnit : Type) (Adeles K)
  have he : integralOutside PUnit S = e ⁻¹' T := by
    ext y
    change (∀ w ∉ S, ∀ i, finiteProjection K w (y i) ∈ w.adicCompletionIntegers K) ↔
      ∀ w ∉ S, finiteProjection K w (y default) ∈ w.adicCompletionIntegers K
    exact ⟨fun h w hw => h w hw default, fun h w hw i => by
      rw [Unique.eq_default i]
      exact h w hw⟩
  have hsingle : (μ.restrict T).map (kpSelectedPlaceCoordinates S) = c • M := by
    rw [← (measurePreserving_funUnique μ PUnit).map_eq, e.restrict_map, ← he,
      Measure.map_map (measurable_kpSelectedPlaceCoordinates S) e.measurable]
    exact kpMapSelectedPlaceHaar PUnit μ ν hμ hν
  have hT : integralOutside ι S = Set.univ.pi (fun _ : ι => T) := by
    ext y
    simp only [mem_integralOutside_iff, mem_univ_pi, T, mem_ofPred_eq]
    exact ⟨fun h i w hw => h w hw i, fun h w hw i => h i w hw⟩
  let : (complexStandardMeasure.measure).IsAddHaarMeasure := complexStandardMeasure.isAddHaar
  let : SigmaFinite M := by
    unfold M kpSelectedPlaceMeasure
    infer_instance
  have hc : c ≠ ∞ := ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr kpSelectedPlaceCovolume_pos).ne'
  let : SigmaFinite (c • M) := by
    rw [← ENNReal.coe_toNNReal hc]
    change SigmaFinite (c.toNNReal • M)
    infer_instance
  have hσ : ∀ _ : ι, SigmaFinite ((μ.restrict T).map (kpSelectedPlaceCoordinates S)) := by
    intro _
    rw [hsingle]
    infer_instance
  rw [hT, Measure.restrict_pi_pi,
    Measure.pi_map_pi (hμ := hσ) (fun _ => (measurable_kpSelectedPlaceCoordinates S).aemeasurable)]
  simp_rw [hsingle]
  refine Measure.pi_eq fun t _ => ?_
  simp only [Measure.smul_apply, smul_eq_mul, Measure.pi_pi,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, c, M]

/-- The integral of a measurable joint function of the selected coordinates is the local product
integral times the corresponding power of the inverse covolume. -/
theorem kpSetIntegralSelectedPlaceProductHaar {ι : Type v} [Fintype ι] {μ : Measure (Adeles K)}
    (hμ : IsCovolumeOneAdeleHaar μ)
    (ν : ∀ w : S, Measure (FiniteCompletion K w.1)) [∀ w, (ν w).IsAddHaarMeasure]
    (hν : ∀ w, ν w (w.1.adicCompletionIntegers K) = 1)
    {G : (ι → mixedEmbedding.mixedSpace K × (∀ w : S, FiniteCompletion K w.1)) → ℂ}
    (hG : Measurable G) :
    (∫ y in integralOutside ι S, G (fun i => kpSelectedPlaceCoordinates S (y i))
        ∂(Measure.pi fun _ : ι => μ)) =
      ((kpSelectedPlaceCovolume K)⁻¹ ^ Fintype.card ι : ℝ) *
        ∫ p, G p ∂(Measure.pi fun _ : ι => kpSelectedPlaceMeasure ν) := by
  have hmeas : Measurable (fun (y : ι → Adeles K) i => kpSelectedPlaceCoordinates S (y i)) :=
    Measurable.of_eval fun i => (measurable_kpSelectedPlaceCoordinates S).comp (measurable_pi_apply i)
  rw [← integral_map_of_stronglyMeasurable hmeas hG.stronglyMeasurable,
    kpMapSelectedPlaceProductHaar ι μ ν hμ hν, integral_smul_measure,
    ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofReal kpSelectedPlaceCovolume_pos.le,
    Complex.real_smul]

end Langlands.KazhdanPatterson
