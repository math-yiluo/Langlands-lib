import Langlands.Analysis.ConcentratingProductIntegral
import Langlands.Analysis.WeightedProductIntegral
import Langlands.Covering.KazhdanPatterson.KPSelectedEulerTail

/-! # Euler-normalized integrals on selected-place rectangles -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter MeasureTheory Set
open Langlands.Analysis Langlands.Global
open Langlands.Global.RankinSelbergGlobal.RectangleTate
open scoped Classical ENNReal NNReal _root_.Topology

attribute [local instance] completionMeasurableSpace completionBorelSpace completionSecondCountable

universe u

variable {K : Type u} [Field K] [NumberField K] (S : Finset (FinitePlace K))
  (ν : ∀ v : S, Measure (FiniteCompletion K v.1))

local notation "I" => KPSelectedProductIndex S
local notation "F" => KPSelectedProductCompletion S
set_option quotPrecheck false in
local notation "X" => (∀ j : I, F j)

/-- The selected Euler multiplier is the product of the local ratios. -/
def kpSelectedEulerProductRatio (z : ℂ) : ℂ := ∏ j : I, kpSelectedEulerRatio S j z

theorem differentiableOn_kpSelectedEulerProductRatio :
    DifferentiableOn ℂ (kpSelectedEulerProductRatio S) {z : ℂ | 0 < z.re} :=
  DifferentiableOn.fun_finsetProd fun j _ => differentiableOn_kpSelectedEulerRatio S j

/-- The compact box that contains the images of every cut rectangle. -/
def kpSelectedUnitBox : Set X := univ.pi (fun j => Metric.closedBall (0 : F j) 1)

theorem isCompact_kpSelectedUnitBox : IsCompact (kpSelectedUnitBox S) :=
  isCompact_univ_pi (isCompact_kpSelectedClosedBall S)

theorem kpSelectedUnitBox_mem_nhds : kpSelectedUnitBox S ∈ 𝓝 (0 : X) := by
  rw [nhds_pi, kpSelectedUnitBox]
  apply Filter.univ_pi_mem_pi (fun j => Metric.closedBall_mem_nhds _ zero_lt_one)
  simp [Filter.cofinite_eq_bot]

/-- The rectangle specified by a compact piece or a tail in each coordinate. -/
def kpSelectedCutRectangle (n : ℕ) (a : ∀ j : I, Option (F j)ˣ) : Set X :=
  univ.pi fun j => kpSelectedCutRegion n (a j)

/-- Coordinatewise inversion on the tails of a cut rectangle. -/
def kpSelectedRectangleCoordinate (a : ∀ j : I, Option (F j)ˣ) (x : X) : X :=
  fun j => kpSelectedCutCoordinate (a j) (x j)

/-- The product of the local absolute densities on a cut rectangle. -/
def kpSelectedRectangleDensity (t : ℝ) (a : ∀ j : I, Option (F j)ˣ) (x : X) : ℝ≥0 :=
  ∏ j : I, kpSelectedCutDensity (kpSelectedNormDegree S j) t (a j) (x j)

theorem kpSelectedRectangleCoordinate_mem_unitBox {n : ℕ} {a : ∀ j : I, Option (F j)ˣ}
    {x : X} (hx : x ∈ kpSelectedCutRectangle S n a) :
    kpSelectedRectangleCoordinate S a x ∈ kpSelectedUnitBox S :=
  fun j hj => kpSelectedCutCoordinate_mem_closedBall (hx j hj)

private theorem pi_smul_selected (μ : ∀ j : I, Measure (F j)) [∀ j, IsFiniteMeasure (μ j)]
    (c : I → ℝ≥0∞) (hc : ∀ j, c j ≠ ∞) :
    Measure.pi (fun j => c j • μ j) = (∏ j, c j) • Measure.pi μ := by
  have (j : I) : IsFiniteMeasure (c j • μ j) := Measure.smul_finite (μ j) (hc j)
  refine Measure.pi_eq (μ := fun j => c j • μ j) fun s _ => ?_
  rw [Measure.smul_apply, smul_eq_mul, Measure.pi_pi]
  simp only [Measure.smul_apply, smul_eq_mul, Finset.prod_mul_distrib]

private theorem continuous_integrable_unitBox {μ : Measure X} [IsFiniteMeasure μ]
    {f : X → ℂ} (hf : Continuous f) : Integrable ((kpSelectedUnitBox S).indicator f) μ := by
  have hB := isCompact_kpSelectedUnitBox S
  exact (integrable_indicator_iff hB.measurableSet).mpr (hf.continuousOn.integrableOn_compact hB)

/-- A continuous function of the inverse coordinates has a finite weighted integral on each
rectangle. Its Euler-normalized limit is the value at the origin times the product of the
limiting coordinate masses. -/
def KPSelectedEulerRectangleStatement [∀ v, (ν v).IsAddHaarMeasure] : Prop :=
  ∀ (n : ℕ) [NeZero n], (primitiveRoots n K).Nonempty →
    (∀ v, ν v (v.1.adicCompletionIntegers K) = 1) →
    ∀ (a : ∀ j : I, Option (F j)ˣ) (H : ℂ × X → ℂ), Continuous H →
      (∀ (t : ℝ), 0 < t → ∀ z : ℂ,
        IntegrableOn (fun x => kpSelectedRectangleDensity S t a x •
          H (z, kpSelectedRectangleCoordinate S a x)) (kpSelectedCutRectangle S n a)
            (Measure.pi (kpSelectedProductHaar S ν))) ∧
      Tendsto (fun t : ℝ => kpSelectedEulerProductRatio S ((n : ℂ) * (t : ℂ)) *
        ∫ x in kpSelectedCutRectangle S n a, kpSelectedRectangleDensity S t a x •
          H ((n : ℂ) * (t : ℂ), kpSelectedRectangleCoordinate S a x)
          ∂Measure.pi (kpSelectedProductHaar S ν))
        (𝓝[>] (0 : ℝ))
        (𝓝 (((∏ j : I, (a j).elim 0 (fun _ => kpSelectedPowerClassMass S n j) : ℝ) : ℂ) *
          H (0, 0)))

set_option maxHeartbeats 850000 in
theorem kpSelectedEulerRectangle [∀ v, (ν v).IsAddHaarMeasure] :
    KPSelectedEulerRectangleStatement S ν := by
  intro n hn hζ hν a H hH
  let B := kpSelectedUnitBox S
  let G (z : ℂ) := B.indicator (fun x : X => H (z, x))
  let A (j : I) := kpSelectedCutRegion n (a j)
  let d (t : ℝ) (j : I) := kpSelectedCutDensity (kpSelectedNormDegree S j) t (a j)
  let g (j : I) := kpSelectedCutCoordinate (a j)
  let m (j : I) := (a j).elim 0 (fun _ => kpSelectedPowerClassMass S n j)
  let μ := kpSelectedProductHaar S ν
  let η (t : ℝ) := weightedCoordinateMeasure μ A (d t) g
  let μE (t : ℝ) (j : I) := if 0 < t then kpSelectedEulerTailMeasure S ν n j (a j) t else 0
  let l := 𝓝[>] (0 : ℝ)
  let zt (t : ℝ) : ℂ := (n : ℂ) * (t : ℂ)
  have hlocal (j : I) := kpSelectedEulerTail S ν n hζ hν j (a j)
  have hA : MeasurableSet (kpSelectedCutRectangle S n a) :=
    MeasurableSet.univ_pi fun j => (hlocal j).1
  have hB : IsCompact B := isCompact_kpSelectedUnitBox S
  have hBV : B ∈ 𝓝 (0 : X) := kpSelectedUnitBox_mem_nhds S
  have hGc (z : ℂ) : Continuous (fun x : X => H (z, x)) :=
    hH.comp (continuous_const.prodMk continuous_id)
  have hG (z : ℂ) : StronglyMeasurable (G z) :=
    (hGc z).stronglyMeasurable.indicator hB.measurableSet
  have hη (t : ℝ) (ht : 0 < t) (j : I) : IsFiniteMeasure (η t j) := by
    have := ((hlocal j).2.1 t ht).1
    exact Measure.isFiniteMeasure_map (kpSelectedCutMeasure (μ j) n
      (kpSelectedNormDegree S j) t (a j)) (g j)
  have hG_eq (z : ℂ) {x : X} (hx : x ∈ kpSelectedCutRectangle S n a) :
      G z (fun j => g j (x j)) = H (z, kpSelectedRectangleCoordinate S a x) :=
    indicator_of_mem (kpSelectedRectangleCoordinate_mem_unitBox S hx) _
  have hrect (t : ℝ) (ht : 0 < t) (z : ℂ) :
      (∫ y, G z y ∂Measure.pi (η t)) =
        (∫ x in kpSelectedCutRectangle S n a, kpSelectedRectangleDensity S t a x •
          H (z, kpSelectedRectangleCoordinate S a x) ∂Measure.pi μ) ∧
      IntegrableOn (fun x => kpSelectedRectangleDensity S t a x •
        H (z, kpSelectedRectangleCoordinate S a x)) (kpSelectedCutRectangle S n a) (Measure.pi μ) := by
    have (j : I) := hη t ht j
    have h := weightedProductIntegral μ A (d t) g (G z) (fun j => inferInstance)
      (fun j => inferInstance) (fun j => measurable_kpSelectedCutDensity _ _ (a j))
      (fun j => measurable_kpSelectedCutCoordinate (a j)) (hG z)
    have heq : EqOn (fun x => kpSelectedRectangleDensity S t a x • G z (fun j => g j (x j)))
        (fun x => kpSelectedRectangleDensity S t a x • H (z, kpSelectedRectangleCoordinate S a x))
        (kpSelectedCutRectangle S n a) := fun x hx => congrArg (_ • ·) (hG_eq z hx)
    constructor
    · exact h.1.trans (setIntegral_congr_fun hA heq)
    · exact (integrableOn_congr_fun heq hA).mp
        (h.2.mp (continuous_integrable_unitBox S (hGc z)))
  refine ⟨fun t ht z => (hrect t ht z).2, ?_⟩
  have hμE (t : ℝ) (j : I) : IsFiniteMeasure (μE t j) := by
    by_cases ht : 0 < t
    · simpa only [μE, ite_eq_left ht] using (hlocal j).2.1 t ht |>.2
    · simp only [μE, ite_eq_right ht]
      infer_instance
  have hlim (j : I) (U : Set (F j)) (hU : IsOpen U) (h0 : 0 ∈ U) :
      Tendsto (fun t => (μE t j).real U) l (𝓝 (m j)) := by
    refine ((hlocal j).2.2 hU h0).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    simp only [μE, ite_eq_left ht]
  have hzt : Continuous zt := continuous_const.mul Complex.continuous_ofReal
  have hzt0 : zt 0 = 0 := by simp [zt]
  let H₀ := H (0, 0)
  have hH₀ : Tendsto (fun p : ℝ × X => H (zt p.1, p.2)) (l ×ˢ 𝓝 (0 : X)) (𝓝 H₀) := by
    have hcont : Continuous (fun p : ℝ × X => H (zt p.1, p.2)) :=
      hH.comp ((hzt.comp continuous_fst).prodMk continuous_snd)
    have h := hcont.continuousAt
      (x := ((0 : ℝ), (0 : X))) |>.tendsto
    rw [nhds_prod_eq] at h
    simpa only [hzt0, H₀] using h.mono_left (Filter.prod_mono nhdsWithin_le_nhds le_rfl :
      l ×ˢ 𝓝 (0 : X) ≤ 𝓝 (0 : ℝ) ×ˢ 𝓝 (0 : X))
  have hGc₀ : Tendsto (fun p : ℝ × X => G (zt p.1) p.2) (l ×ˢ 𝓝 (0 : X)) (𝓝 H₀) := by
    refine hH₀.congr' ?_
    filter_upwards [tendsto_snd hBV] with p (hp : p.2 ∈ B)
    exact (indicator_of_mem hp (fun x : X => H (zt p.1, x))).symm
  obtain ⟨C, hC⟩ := (((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod hB).image
    ((hH.comp ((hzt.comp continuous_fst).prodMk continuous_snd)).sub continuous_const)).isBounded
      |>.exists_norm_le
  have hbound : ∃ C : ℝ, ∀ᶠ t in l, ∀ x : X, ‖G (zt t) x - H₀‖ ≤ C := by
    refine ⟨max C ‖H₀‖, ?_⟩
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)] with t
      (ht : 0 < t) (ht' : t < 1) x
    by_cases hx : x ∈ B
    · rw [show G (zt t) x = H (zt t, x) from indicator_of_mem hx _]
      exact (hC _ ⟨(t, x), ⟨⟨ht.le, ht'.le⟩, hx⟩, rfl⟩).trans (le_max_left _ _)
    · rw [show G (zt t) x = 0 from indicator_of_notMem hx _, zero_sub, norm_neg]
      exact le_max_right _ _
  have hprod := concentratingProductIntegral l μE (fun t x => G (zt t) x) 0 m H₀
    (fun j => hlim j univ isOpen_univ (mem_univ _)) (fun j U hU h0 => hlim j U hU h0)
    (Eventually.of_forall fun t => (hG (zt t)).aestronglyMeasurable) hbound hGc₀
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have (j : I) := hη t ht j
  let c (j : I) := ENNReal.ofReal (kpSelectedEulerRatio S j (zt t)).re
  have hc : ∀ j : I, c j ≠ ∞ := fun _ => ENNReal.ofReal_ne_top
  have hμEeq : μE t = fun j => c j • η t j := by
    funext j
    simp only [μE, ite_eq_left ht]
    rfl
  have hcast (j : I) : (c j).toReal = (kpSelectedEulerRatio S j (zt t)).re ∧
      kpSelectedEulerRatio S j (zt t) = ((c j).toReal : ℂ) := by
    have hj := kpSelectedEulerRatio_ofReal S j
      (mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))) ht)
    have hj' : 0 < (kpSelectedEulerRatio S j (zt t)).re ∧
        kpSelectedEulerRatio S j (zt t) = ((kpSelectedEulerRatio S j (zt t)).re : ℂ) := by
      simpa only [Complex.ofReal_mul, Complex.ofReal_natCast, zt] using hj
    exact ⟨ENNReal.toReal_ofReal hj'.1.le, hj'.2.trans (congrArg Complex.ofReal
      (ENNReal.toReal_ofReal hj'.1.le).symm)⟩
  rw [hμEeq, pi_smul_selected S _ c hc, integral_smul_measure, (hrect t ht (zt t)).1,
    Complex.real_smul, ENNReal.toReal_prod, Complex.ofReal_prod, kpSelectedEulerProductRatio]
  congr 1
  exact Finset.prod_congr rfl fun j _ => (hcast j).2.symm

end Langlands.KazhdanPatterson
