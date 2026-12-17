import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.Analysis.Complex.Basic

/-! # Measure normalization for a product of two radical groups -/

noncomputable section

open MeasureTheory MeasureTheory.Measure

namespace Langlands.Endoscopy.GenericIntertwining

/-- Multiplication coordinates in a radical group. The second group is
normalized by the first. The two maps can include conjugations of the factors. -/
structure RadicalProduct (X Y Z : Type*) [Group X] [Group Y] [Group Z]
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] where
  left : X →* Z
  right : Y →* Z
  chart : X × Y ≃ₜ Z
  mul : ∀ x y, chart (x, y) = left x * right y
  normal : ∀ x y, ∃ v, right y * left x = left x * right v

namespace RadicalProduct

variable {X Y Z : Type*} [Group X] [Group Y] [Group Z]
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  (p : RadicalProduct X Y Z)

/-- The change to the second coordinate when the first coordinate moves
past a fixed element of the second group. -/
def correction (y : Y) (x : X) : Y := (p.chart.symm (p.right y * p.left x)).2

theorem correction_spec (y : Y) (x : X) :
    p.right y * p.left x = p.left x * p.right (p.correction y x) := by
  obtain ⟨v, h⟩ := p.normal x y
  rw [correction, h, ← p.mul, p.chart.symm_apply_apply]
  exact p.mul x v

variable [IsTopologicalGroup Z]

theorem continuous_correction (y : Y) : Continuous (p.correction y) := by
  have hl : Continuous p.left := by
    have h : (fun x => p.left x) = fun x => p.chart (x, 1) := by
      funext x
      rw [p.mul, map_one, mul_one]
    rw [show (p.left : X → Z) = _ from h]
    exact p.chart.continuous.comp (continuous_id.prodMk continuous_const)
  exact continuous_snd.comp (p.chart.symm.continuous.comp (continuous_const.mul hl))

variable [IsTopologicalGroup X] [IsTopologicalGroup Y]
  [SecondCountableTopology Y]
  [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
  [BorelSpace X] [BorelSpace Y] [BorelSpace Z]
  (μ : Measure X) (ν : Measure Y) [μ.IsHaarMeasure] [ν.IsHaarMeasure] [SFinite μ] [SFinite ν]

/-- In first-then-second order left Haar measure is the image of product Haar
measure up to normalization. No invariance under conjugation is needed. -/
theorem map_isHaarMeasure : ((μ.prod ν).map p.chart).IsHaarMeasure := by
  have : IsFiniteMeasureOnCompacts ((μ.prod ν).map p.chart) :=
    IsFiniteMeasureOnCompacts.map (μ.prod ν) p.chart
  have : IsOpenPosMeasure ((μ.prod ν).map p.chart) :=
    p.chart.continuous.isOpenPosMeasure_map p.chart.surjective
  refine { map_mul_left_eq_self := fun z => ?_ }
  obtain ⟨⟨x, y⟩, rfl⟩ := p.chart.surjective z
  let T : X × Y → X × Y := fun t => (x * t.1, p.correction y t.1 * t.2)
  have hT : MeasurePreserving T (μ.prod ν) (μ.prod ν) :=
    (measurePreserving_mul_left μ x).skew_product
      (((p.continuous_correction y).comp continuous_fst).mul continuous_snd).measurable
      (.of_forall fun t => map_mul_left_eq_self ν (p.correction y t))
  have he : (fun z => p.chart (x, y) * z) ∘ p.chart = p.chart ∘ T := by
    funext ⟨u, v⟩
    simp only [Function.comp_apply, T, p.mul, map_mul]
    rw [mul_assoc, ← mul_assoc (p.right y), p.correction_spec]
    simp only [mul_assoc]
  rw [Measure.map_map (measurable_const_mul _) p.chart.continuous.measurable, he,
    ← Measure.map_map p.chart.continuous.measurable hT.measurable, hT.map_eq]

variable [LocallyCompactSpace Z] [SecondCountableTopology Z]
  (ξ : Measure Z) [ξ.IsHaarMeasure]

/-- It suffices to compare volumes on a single set of positive finite mass. -/
theorem measurePreserving (C : Set Z) (hC : MeasurableSet C)
    (h₀ : ξ C ≠ 0) (hfin : ξ C ≠ ⊤) (hvol : (μ.prod ν) (p.chart ⁻¹' C) = ξ C) :
    MeasurePreserving p.chart (μ.prod ν) ξ := by
  let η := (μ.prod ν).map p.chart
  have : η.IsHaarMeasure := p.map_isHaarMeasure μ ν
  have he := isMulLeftInvariant_eq_smul η ξ
  have hm : η C = ξ C := (Measure.map_apply p.chart.continuous.measurable hC).trans hvol
  have hs : haarScalarFactor η ξ = 1 := by
    have h := congrArg (fun m : Measure Z => m C) he
    simp only [Measure.smul_apply, hm, ENNReal.smul_def, smul_eq_mul] at h
    have hh := h.symm.trans (one_mul (ξ C)).symm
    rwa [ENNReal.mul_left_inj h₀ hfin, ENNReal.coe_eq_one] at hh
  exact ⟨p.chart.continuous.measurable, he.trans (by rw [hs, one_smul])⟩

section Fubini

omit [LocallyCompactSpace Z] [SecondCountableTopology Z]
  [IsTopologicalGroup X] [IsTopologicalGroup Y] [IsTopologicalGroup Z]
  [μ.IsHaarMeasure] [ν.IsHaarMeasure] [ξ.IsHaarMeasure]

/-- Integrate first in the first group, leaving a scalar character factor on
the outer group. Absolute convergence of the full integral implies it for
the resulting outer integral. -/
theorem integral_outer (hp : MeasurePreserving p.chart (μ.prod ν) ξ)
    (F : Z → ℂ) (f : X → Y → ℂ) (H χ : Y → ℂ)
    (hF : Integrable F ξ) (hprod : ∀ x y, F (p.chart (x, y)) = f x y * χ y)
    (hH : ∀ y, (∫ x, f x y ∂μ) = H y) :
    Integrable (fun y => H y * χ y) ν ∧
      (∫ y, H y * χ y ∂ν) = ∫ z, F z ∂ξ := by
  have hf := hp.integrable_comp_of_integrable hF
  have he : (fun y => H y * χ y) = fun y => ∫ x, (F ∘ p.chart) (x, y) ∂μ := by
    funext y
    simp only [Function.comp_apply, hprod, integral_mul_const, hH]
  rw [he]
  refine ⟨hf.integral_prod_right, ?_⟩
  rw [← integral_prod_symm _ hf]
  exact hp.integral_comp p.chart.toMeasurableEquiv.measurableEmbedding F

end Fubini

end RadicalProduct
end Langlands.Endoscopy.GenericIntertwining
