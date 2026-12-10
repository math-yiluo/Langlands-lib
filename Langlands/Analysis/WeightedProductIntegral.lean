import Langlands.HarmonicAnalysis.UnitConjugation.SelfDualPi
import Langlands.Global.RankinSelberg.AdelicSchwartzMellinProduct
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.WithDensity

/-! # Weighted integration on rectangles of finite products -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Analysis

open MeasureTheory Set
open Langlands.Global.RankinSelbergGlobal.AdelicSchwartzMellin
open scoped ENNReal NNReal

variable {I : Type*} [Fintype I] {X Y : I → Type*}
  [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSpace (Y i)]
  (μ : ∀ i, Measure (X i))

private theorem pi_withDensity_prod [∀ i, SigmaFinite (μ i)]
    (d : ∀ i, X i → ℝ≥0) (hd : ∀ i, Measurable (d i))
    [∀ i, SigmaFinite ((μ i).withDensity (fun t => d i t))] :
    Measure.pi (fun i => (μ i).withDensity (fun t => d i t)) =
      (Measure.pi μ).withDensity (fun x => ((∏ i, d i (x i) : ℝ≥0) : ℝ≥0∞)) := by
  refine Measure.pi_eq fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), Measure.restrict_pi_pi]
  simp_rw [ENNReal.ofNNReal_finsetProd]
  rw [Langlands.HarmonicAnalysis.UnitConjugation.lintegral_fintype_prod_eq_prod
    (μ := fun i => (μ i).restrict (s i))
    (fun i t => (d i t : ℝ≥0∞)) (fun i => (hd i).coe_nnreal_ennreal)]
  exact Finset.prod_congr rfl fun i _ => (withDensity_apply _ (hs i)).symm

/-- Restrict one coordinate to a piece, weight it by a nonnegative measurable
density, and push it forward by its coordinate map. -/
def weightedCoordinateMeasure (A : ∀ i, Set (X i)) (d : ∀ i, X i → ℝ≥0)
    (g : ∀ i, X i → Y i) (i : I) : Measure (Y i) :=
  (((μ i).restrict (A i)).withDensity (fun t => d i t)).map (g i)

variable (A : ∀ i, Set (X i)) (d : ∀ i, X i → ℝ≥0) (g : ∀ i, X i → Y i)

private theorem pi_weightedCoordinateMeasure [∀ i, SigmaFinite (μ i)]
    [∀ i, SigmaFinite (weightedCoordinateMeasure μ A d g i)]
    (hd : ∀ i, Measurable (d i)) (hg : ∀ i, Measurable (g i)) :
    Measure.pi (weightedCoordinateMeasure μ A d g) =
      (((Measure.pi μ).restrict (univ.pi A)).withDensity
        (fun x => ((∏ i, d i (x i) : ℝ≥0) : ℝ≥0∞))).map (fun x i => g i (x i)) := by
  have (i : I) : SigmaFinite (((μ i).restrict (A i)).withDensity (fun t => d i t)) :=
    (inferInstance : SigmaFinite (weightedCoordinateMeasure μ A d g i)).of_map _
      (hg i).aemeasurable
  have hmap (i : I) :
      SigmaFinite ((((μ i).restrict (A i)).withDensity (fun t => d i t)).map (g i)) :=
    inferInstanceAs (SigmaFinite (weightedCoordinateMeasure μ A d g i))
  rw [Measure.restrict_pi_pi, ← pi_withDensity_prod _ d hd]
  exact (Measure.pi_map_pi (hμ := hmap) (fun i => (hg i).aemeasurable)).symm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (H : (∀ i, Y i) → E)

/-- Independent coordinate changes on a weighted rectangle give the product
of the individually restricted, weighted, and pushed-forward measures. -/
def WeightedProductIntegralStatement : Prop :=
  (∀ i, SigmaFinite (μ i)) →
  (∀ i, SigmaFinite (weightedCoordinateMeasure μ A d g i)) →
  (∀ i, Measurable (d i)) →
  (∀ i, Measurable (g i)) →
  StronglyMeasurable H →
    ((∫ y, H y ∂Measure.pi (weightedCoordinateMeasure μ A d g)) =
      ∫ x in univ.pi A, (∏ i, d i (x i)) • H (fun i => g i (x i)) ∂Measure.pi μ) ∧
    (Integrable H (Measure.pi (weightedCoordinateMeasure μ A d g)) ↔
      IntegrableOn (fun x => (∏ i, d i (x i)) • H (fun i => g i (x i)))
        (univ.pi A) (Measure.pi μ))

theorem weightedProductIntegral : WeightedProductIntegralStatement μ A d g H := by
  intro hμ hη hd hg hH
  have hg' : Measurable (fun (x : ∀ i, X i) i => g i (x i)) :=
    Measurable.of_eval fun i => (hg i).comp (measurable_pi_apply i)
  have hd' : Measurable (fun x : ∀ i, X i => ∏ i, d i (x i)) :=
    Finset.measurable_prod _ fun i _ => (hd i).comp (measurable_pi_apply i)
  rw [pi_weightedCoordinateMeasure μ A d g hd hg]
  constructor
  · rw [integral_map hg'.aemeasurable hH.aestronglyMeasurable,
      integral_withDensity_eq_integral_smul hd']
  · rw [integrable_map_measure hH.aestronglyMeasurable hg'.aemeasurable,
      integrable_withDensity_iff_integrable_smul hd', IntegrableOn]
    rfl

end Langlands.Analysis
