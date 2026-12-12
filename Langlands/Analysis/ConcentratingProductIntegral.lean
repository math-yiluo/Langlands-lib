import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Complex.Basic

/-! # Integrals against concentrating finite product measures -/

noncomputable section

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace Langlands.Analysis

private theorem tendsto_integral_of_concentration {B X : Type*} [MeasurableSpace X]
    {l : Filter B} (μ : B → Measure X) [∀ b, IsFiniteMeasure (μ b)]
    (f : B → X → ℂ) {m : ℝ} {z : ℂ}
    (hmass : Tendsto (fun b => (μ b).real univ) l (𝓝 m))
    (hf : ∀ᶠ b in l, AEStronglyMeasurable (f b) (μ b))
    (hbound : ∃ C : ℝ, ∀ᶠ b in l, ∀ x, ‖f b x - z‖ ≤ C)
    (hsmall : ∀ δ : ℝ, 0 < δ → ∃ U : Set X, MeasurableSet U ∧
      Tendsto (fun b => (μ b).real Uᶜ) l (𝓝 0) ∧
      ∀ᶠ b in l, ∀ x ∈ U, ‖f b x - z‖ ≤ δ) :
    Tendsto (fun b => ∫ x, f b x ∂μ b) l (𝓝 ((m : ℂ) * z)) := by
  obtain ⟨C, hC⟩ := hbound
  have hg (b : B) (hb : AEStronglyMeasurable (f b) (μ b)) (hCb : ∀ x, ‖f b x - z‖ ≤ C) :
      Integrable (fun x => f b x - z) (μ b) :=
    Integrable.of_bound (hb.sub aestronglyMeasurable_const) C (Eventually.of_forall hCb)
  let M := |m| + 1
  have hM : 0 < M := by dsimp [M]; positivity
  have hmassBound : ∀ᶠ b in l, (μ b).real univ < M :=
    hmass.eventually_lt_const (by dsimp [M]; linarith [le_abs_self m])
  have herr : Tendsto (fun b => ∫ x, (f b x - z) ∂μ b) l (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    let δ := ε / (2 * M)
    have hδ : 0 < δ := by dsimp [δ]; positivity
    obtain ⟨U, hU, hUc, hnear⟩ := hsmall δ hδ
    have hfar : ∀ᶠ b in l, C * (μ b).real Uᶜ < ε / 2 := by
      have h := (tendsto_const_nhds (x := C) (f := l)).mul hUc
      rw [mul_zero] at h
      exact h.eventually_lt_const (by linarith)
    filter_upwards [hf, hC, hmassBound, hnear, hfar] with b hb hCb hMb hnb hfb
    let G : X → ℂ := fun x => f b x - z
    have hnearInt : ‖∫ x in U, G x ∂μ b‖ ≤ δ * (μ b).real U := by
      have h := norm_integral_le_of_norm_le_const
        ((ae_restrict_iff' (μ := μ b) hU).mpr (Eventually.of_forall hnb))
      simpa only [measureReal_def, Measure.restrict_apply_univ] using h
    have hfarInt : ‖∫ x in Uᶜ, G x ∂μ b‖ ≤ C * (μ b).real Uᶜ := by
      have h := norm_integral_le_of_norm_le_const
        (μ := (μ b).restrict Uᶜ) (Eventually.of_forall hCb)
      simpa only [measureReal_def, Measure.restrict_apply_univ] using h
    have hδM : δ * (μ b).real U ≤ ε / 2 := calc
      _ ≤ δ * M := mul_le_mul_of_nonneg_left
        ((measureReal_mono (μ := μ b) (subset_univ U)).trans hMb.le) hδ.le
      _ = ε / 2 := by dsimp [δ]; field_simp
    change dist (∫ x, G x ∂μ b) 0 < ε
    rw [dist_zero_right, ← integral_add_compl hU (hg b hb hCb)]
    exact (norm_add_le _ _).trans_lt ((add_le_add hnearInt hfarInt).trans_lt (by linarith))
  have hmassComplex : Tendsto (fun b => ((μ b).real univ : ℂ) * z) l (𝓝 ((m : ℂ) * z)) :=
    (Complex.continuous_ofReal.continuousAt.tendsto.comp hmass).mul tendsto_const_nhds
  have h := herr.add hmassComplex
  rw [zero_add] at h
  refine h.congr' ?_
  filter_upwards [hf, hC] with b hb hCb
  calc
    _ = ∫ x, (f b x - z + z) ∂μ b := by
      rw [integral_add (hg b hb hCb) (integrable_const z), integral_const, Complex.real_smul]
    _ = _ := by simp

section Product

variable {B I : Type*} [Fintype I] {X : I → Type*}
  [∀ i, TopologicalSpace (X i)] [∀ i, MeasurableSpace (X i)]
  [∀ i, OpensMeasurableSpace (X i)]
  (l : Filter B) (μ : B → ∀ i, Measure (X i)) [∀ b i, IsFiniteMeasure (μ b i)]
  (f : B → (∀ i, X i) → ℂ) (p : ∀ i, X i) (m : I → ℝ) (z : ℂ)

/-- If each coordinate measure's mass on every neighborhood of a point tends
to its limiting total mass, then a bounded jointly converging integrand against
their product has limit given by its point value times the product of masses. -/
def ConcentratingProductIntegralStatement
    {B I : Type*} [Fintype I] {X : I → Type*} [∀ i, TopologicalSpace (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, OpensMeasurableSpace (X i)] (l : Filter B)
    (μ : B → ∀ i, Measure (X i)) [∀ b i, IsFiniteMeasure (μ b i)] (f : B → (∀ i, X i) → ℂ)
    (p : ∀ i, X i) (m : I → ℝ) (z : ℂ) : Prop :=
  (∀ i, Tendsto (fun b => (μ b i).real univ) l (𝓝 (m i))) →
  (∀ i (U : Set (X i)), IsOpen U → p i ∈ U →
    Tendsto (fun b => (μ b i).real U) l (𝓝 (m i))) →
  (∀ᶠ b in l, AEStronglyMeasurable (f b) (Measure.pi (μ b))) →
  (∃ C : ℝ, ∀ᶠ b in l, ∀ x, ‖f b x - z‖ ≤ C) →
  Tendsto (fun w : B × (∀ i, X i) => f w.1 w.2) (l ×ˢ 𝓝 p) (𝓝 z) →
  Tendsto (fun b => ∫ x, f b x ∂Measure.pi (μ b)) l (𝓝 (((∏ i, m i : ℝ) : ℂ) * z))

theorem concentratingProductIntegral : ConcentratingProductIntegralStatement l μ f p m z := by
  classical
  intro hmass hpoint hf hbound hjoint
  have hpi (b : B) (U : ∀ i, Set (X i)) :
      (Measure.pi (μ b)).real (univ.pi U) = ∏ i, (μ b i).real (U i) := by
    simp only [measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
  have htotal : Tendsto (fun b => (Measure.pi (μ b)).real univ) l (𝓝 (∏ i, m i)) := by
    simpa only [measureReal_def, Measure.pi_univ, ENNReal.toReal_prod] using
      tendsto_finsetProd Finset.univ (fun i _ => hmass i)
  refine tendsto_integral_of_concentration _ f htotal hf hbound fun δ hδ => ?_
  obtain ⟨A, hA, V, hV, hAV⟩ := mem_prod_iff.mp (Metric.tendsto_nhds.mp hjoint δ hδ)
  rw [nhds_pi, mem_pi'] at hV
  obtain ⟨J, T, hT, hTV⟩ := hV
  choose U hUT hU hpU using fun i => mem_nhds_iff.mp (hT i)
  have hmeas : MeasurableSet (univ.pi U) :=
    MeasurableSet.pi countable_univ fun i _ => (hU i).measurableSet
  have hpiLimit : Tendsto (fun b => (Measure.pi (μ b)).real (univ.pi U)) l (𝓝 (∏ i, m i)) :=
    (tendsto_finsetProd Finset.univ (fun i _ => hpoint i (U i) (hU i) (hpU i))).congr'
      (Eventually.of_forall fun b => (hpi b U).symm)
  refine ⟨univ.pi U, hmeas, ?_, ?_⟩
  · simpa only [measureReal_compl hmeas, sub_self] using htotal.sub hpiLimit
  · filter_upwards [hA] with b hb x hx
    have hxV : x ∈ V := hTV fun i _ => hUT i (hx i (mem_univ i))
    have hdist : dist (f b x) z < δ := hAV (show (b, x) ∈ A ×ˢ V from ⟨hb, hxV⟩)
    simpa only [dist_eq_norm] using hdist.le

end Product

end Langlands.Analysis
