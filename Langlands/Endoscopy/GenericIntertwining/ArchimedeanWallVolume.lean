import Langlands.Representation.RealReductive.ParabolicNilradicalLangHaar

/-! # Haar volume in global coordinates with linear contractions -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall

open Langlands.LinearLieGroup Function Set Filter
open _root_.MeasureTheory _root_.MeasureTheory.Measure
open scoped _root_.Topology ENNReal NNReal

universe v

local notation "E" d:max => Fin d → ℝ

/-- A global chart with a sequence of group automorphisms acting as linear
contractions in its coordinates. -/
structure ContractingChart (d : ℕ) (N : Type v) [Group N] [TopologicalSpace N] where
  chart : (E d) ≃ₜ N
  act : ℕ → N ≃ₜ* N
  lin : ℕ → (E d) ≃L[ℝ] (E d)
  equivariant : ∀ i, chart ∘ lin i = act i ∘ chart
  contracts : ∀ x, Tendsto (fun i => lin i x) atTop (𝓝 0)

namespace ContractingChart

variable {d : ℕ} {N : Type v} [Group N] [TopologicalSpace N] [IsTopologicalGroup N]
  [MeasurableSpace N] [BorelSpace N] [LocallyCompactSpace N] [SecondCountableTopology N]
  (A : ContractingChart d N) {μ : Measure N} [IsHaarMeasure μ]
  {δ : (E d) → ℝ} {U : Set (E d)}

private theorem transport (i : ℕ) (hU : IsOpen U) (h0 : 0 ∈ U)
    (hc : Continuous δ) (hn : ∀ x, 0 ≤ δ x) (hp : 0 < δ 0)
    (h : IsChartDensity μ A.chart U δ) :
    IsChartDensity μ A.chart (A.lin i ⁻¹' U) (δ ∘ A.lin i) := by
  let f := A.lin i
  let g := (A.act i).toHomeomorph
  let c := haarScalarFactor (μ.map (A.act i).symm) μ
  have hpos : 0 < c := haarScalarFactor_pos_of_isHaarMeasure _ _
  have hmap : μ.map g.symm = c • μ :=
    isMulLeftInvariant_eq_smul (μ.map (A.act i).symm) μ
  have hscale (S : Set (E d)) (hs : MeasurableSet S) :
      μ ((A.chart ∘ f) '' S) = (c : ℝ≥0∞) * μ (A.chart '' S) := by
    have he : A.chart ∘ f = g ∘ A.chart := A.equivariant i
    rw [he, image_comp, g.image_eq_preimage_symm, ← map_apply g.symm.measurable
      (A.chart.measurableEmbedding.measurableSet_image' hs), hmap]
    rfl
  have hd : IsChartDensity μ (A.chart ∘ f) (f ⁻¹' U)
      (fun x => δ (f x) * |f.toContinuousLinearMap.det|) :=
    h.comp (fun _ _ => f.toContinuousLinearMap.hasFDerivAt) (fun _ hx => hx)
  have he : |f.toContinuousLinearMap.det| = (c : ℝ) := by
    let V := U ∩ f ⁻¹' U
    have hs : IsChartDensity μ (A.chart ∘ f) V (fun x => (c : ℝ) * δ x) := by
      intro S hS hSm _
      rw [hscale S hSm, h S (hS.trans inter_subset_left) hSm A.chart.injective.injOn]
      simp only [ENNReal.ofReal_mul c.coe_nonneg, ENNReal.ofReal_coe_nnreal]
      rw [lintegral_const_mul _ hc.measurable.ennreal_ofReal]
    have hV : IsOpen V := hU.inter (hU.preimage f.continuous)
    have hV0 : 0 ∈ V := ⟨h0, by simpa only [mem_preimage, map_zero] using h0⟩
    have H := (hd.mono inter_subset_right).eqOn hs hV
      (A.chart.injective.comp f.injective).injOn
      ((hc.comp f.continuous).mul continuous_const).continuousOn
      (continuous_const.mul hc).continuousOn (fun _ _ => mul_nonneg (hn _) (abs_nonneg _))
      (fun _ _ => mul_nonneg c.coe_nonneg (hn _)) hV0
    change δ (f 0) * |f.toContinuousLinearMap.det| = (c : ℝ) * δ 0 at H
    rw [map_zero, mul_comm (c : ℝ)] at H
    exact mul_left_cancel₀ hp.ne' H
  intro S hS hSm _
  apply (ENNReal.mul_right_inj (ENNReal.coe_ne_zero.mpr hpos.ne') ENNReal.coe_ne_top).mp
  rw [← hscale S hSm, hd S hS hSm (A.chart.injective.comp f.injective).injOn, he]
  simp_rw [mul_comm _ (c : ℝ), ENNReal.ofReal_mul c.coe_nonneg, ENNReal.ofReal_coe_nnreal]
  exact lintegral_const_mul _ (hc.comp f.continuous).measurable.ennreal_ofReal

theorem map_symm (hU : IsOpen U) (h0 : 0 ∈ U) (hc : Continuous δ)
    (hn : ∀ x, 0 ≤ δ x) (hp : 0 < δ 0) (h : IsChartDensity μ A.chart U δ) :
    μ.map A.chart.symm = ENNReal.ofReal (δ 0) • (volume : Measure (E d)) := by
  let V := fun i => A.lin i ⁻¹' U
  have hv (i) : IsOpen (V i) := hU.preimage (A.lin i).continuous
  have hev (x : E d) : ∀ᶠ i in atTop, x ∈ V i := (A.contracts x).eventually (hU.mem_nhds h0)
  have hu : ⋃ i, V i = univ := eq_univ_of_forall fun x => mem_iUnion.mpr (hev x).exists
  have ht := fun i => A.transport i hU h0 hc hn hp h
  have hx (i) (x : E d) (hi : x ∈ V i) : δ (A.lin i x) = δ 0 := by
    have : ∀ᶠ j in atTop, δ (A.lin j x) = δ (A.lin i x) := by
      filter_upwards [hev x] with j hj
      exact ((ht j).mono inter_subset_left).eqOn ((ht i).mono inter_subset_right)
        ((hv j).inter (hv i)) A.chart.injective.injOn
        (hc.comp (A.lin j).continuous).continuousOn (hc.comp (A.lin i).continuous).continuousOn
        (fun _ _ => hn _) (fun _ _ => hn _) (show x ∈ V j ∩ V i from ⟨hj, hi⟩)
    exact tendsto_nhds_unique_of_eventuallyEq ((hc.tendsto _).comp (A.contracts x))
      tendsto_const_nhds this |>.symm
  apply_fun fun ν : Measure (E d) => ν.restrict univ using
    (show Injective (fun ν : Measure (E d) => ν.restrict univ) by simp [Injective])
  rw [← hu, restrict_iUnion_congr]
  intro i
  ext1 S hS
  have hm := hS.inter (hv i).measurableSet
  rw [restrict_apply hS, restrict_apply hS, map_apply A.chart.symm.measurable hm,
    ← A.chart.image_eq_preimage_symm, ht i _ inter_subset_right hm A.chart.injective.injOn,
    Measure.smul_apply, smul_eq_mul]
  rw [← setLIntegral_const (μ := volume)]
  exact setLIntegral_congr_fun hm fun x hx' => congrArg ENNReal.ofReal (hx i x hx'.2)

theorem isHaarMeasure_map (hU : IsOpen U) (h0 : 0 ∈ U) (hc : Continuous δ)
    (hn : ∀ x, 0 ≤ δ x) (hp : 0 < δ 0) (h : IsChartDensity μ A.chart U δ) :
    IsHaarMeasure (volume.map A.chart) := by
  let c := ENNReal.ofReal (δ 0)
  have hc0 : c ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hct : c ≠ ∞ := ENNReal.ofReal_ne_top
  have hμ : μ = c • volume.map A.chart := by
    have he := congrArg (Measure.map A.chart) (A.map_symm hU h0 hc hn hp h)
    rw [Measure.map_map A.chart.measurable A.chart.symm.measurable,
      show A.chart ∘ A.chart.symm = id from funext A.chart.apply_symm_apply,
      Measure.map_id, Measure.map_smul _ A.chart.measurable.aemeasurable] at he
    exact he
  have he : c⁻¹ • μ = volume.map A.chart := by
    rw [hμ, smul_smul, ENNReal.inv_mul_cancel hc0 hct, one_smul]
  rw [← he]
  exact IsHaarMeasure.smul μ (ENNReal.inv_ne_zero.mpr hct) (ENNReal.inv_ne_top.mpr hc0)

end ContractingChart

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall
