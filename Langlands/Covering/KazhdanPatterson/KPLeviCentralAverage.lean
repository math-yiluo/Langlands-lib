import Langlands.Covering.KazhdanPatterson.KPLeviQuotientProduct

/-! # Removing a finite central ambiguity from a measure comparison -/
noncomputable section
set_option autoImplicit false

namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory
open scoped ENNReal

variable {A X Y : Type} [Fintype A] [MeasurableSpace X] [MeasurableSpace Y]
  (T : A → Y → Y)

/-- Sum a test over the finite group, counting elements even if the action has stabilizers. -/
def centralOrbitSum (u : Y → ℝ≥0∞) (y : Y) : ℝ≥0∞ := ∑ a, u (T a y)

theorem lintegral_centralOrbitSum {ν : Measure Y} (hν : ∀ a, MeasurePreserving (T a) ν ν)
    {u : Y → ℝ≥0∞} (hu : Measurable u) :
    ∫⁻ y, centralOrbitSum T u y ∂ν = Fintype.card A * ∫⁻ y, u y ∂ν := by
  unfold centralOrbitSum
  rw [lintegral_finsetSum (f := fun a y => u (T a y)) _ (fun a _ => hu.comp (hν a).measurable)]
  simp only [fun a => (hν a).lintegral_comp hu, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]

variable [Group A] (hm : ∀ a b y, T a (T b y) = T (b * a) y)
include hm

/-- Two invariant pushforwards agree if their defining maps differ pointwise by a group element. -/
theorem map_eq_of_central_orbit {μ : Measure X} {f g : X → Y} (hf : Measurable f) (hg : Measurable g)
    (hfT : ∀ a, MeasurePreserving (T a) (μ.map f) (μ.map f))
    (hgT : ∀ a, MeasurePreserving (T a) (μ.map g) (μ.map g))
    (h : ∀ x, ∃ a, g x = T a (f x)) : μ.map f = μ.map g := by
  ext U hU
  let u : Y → ℝ≥0∞ := U.indicator 1
  have hu : Measurable u := measurable_one.indicator hU
  have hs : Measurable (centralOrbitSum T u) :=
    Finset.measurable_fun_sum _ (fun a _ => hu.comp (hfT a).measurable)
  have he : ∀ x, centralOrbitSum T u (g x) = centralOrbitSum T u (f x) := by
    intro x
    obtain ⟨b,hb⟩ := h x
    simp only [centralOrbitSum, hb, hm]
    exact Equiv.sum_comp (Equiv.mulLeft b) (fun a => u (T a (f x)))
  have hc : (Fintype.card A : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  apply (ENNReal.mul_right_inj hc (ENNReal.natCast_ne_top _)).mp
  rw [← lintegral_indicator_one hU, ← lintegral_indicator_one (μ := μ.map g) hU]
  change _ * (∫⁻ y, u y ∂μ.map f) = _ * (∫⁻ y, u y ∂μ.map g)
  rw [← lintegral_centralOrbitSum T hfT hu, ← lintegral_centralOrbitSum T hgT hu,
    lintegral_map hs hf, lintegral_map hs hg]
  simp only [he]

/-- A measure-preserving transformation on the source can implement a transformation
of the target up to a pointwise error in the finite centre. -/
theorem measurePreserving_of_central_orbit {μ : Measure X} {f : X → Y} (hf : Measurable f)
    (hfT : ∀ a, MeasurePreserving (T a) (μ.map f) (μ.map f))
    {R : X → X} (hR : MeasurePreserving R μ μ) {S : Y → Y} (hS : Measurable S)
    (hc : ∀ a y, T a (S y) = S (T a y)) (h : ∀ x, ∃ a, f (R x) = T a (S (f x))) :
    MeasurePreserving S (μ.map f) (μ.map f) := by
  have e : μ.map (f ∘ R) = μ.map f := by rw [← Measure.map_map hf hR.measurable, hR.map_eq]
  refine ⟨hS, ?_⟩
  rw [Measure.map_map hS hf]
  refine (map_eq_of_central_orbit T hm (hS.comp hf) (hf.comp hR.measurable) ?_ ?_ h).trans e
  · intro a
    refine ⟨(hfT a).measurable, ?_⟩
    rw [← Measure.map_map hS hf, Measure.map_map (hfT a).measurable hS,
      show T a ∘ S = S ∘ T a from funext (hc a), ← Measure.map_map hS (hfT a).measurable,
      (hfT a).map_eq]
  · rw [e]
    exact hfT

end Langlands.KazhdanPatterson
