import Langlands.Endoscopy.Tempered.MixedChartStatement

/-! # Comparing the chart product with its value at zero increment -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Filter
open scoped _root_.Topology

universe g y f
namespace MixedChart

/-- Small scalars take a fixed compact set into a prescribed neighborhood of zero. -/
theorem shrink {F : Type f} [Field F] [TopologicalSpace F] {Y : Type y}
    [AddCommGroup Y] [Module F Y] [TopologicalSpace Y] [ContinuousSMul F Y]
    {L B : Set Y} (hc : IsCompact L) (hb : B ∈ 𝓝 (0 : Y)) :
    ∀ᶠ s : F in 𝓝 0, ∀ z ∈ L, s • z ∈ B := by
  obtain ⟨U, hU, hu, h0⟩ := mem_nhds_iff.mp hb
  have hs : ({0} : Set F) ×ˢ L ⊆ (fun r : F × Y => r.1 • r.2) ⁻¹' U := by
    rintro ⟨t, z⟩ ⟨ht, -⟩
    change t = 0 at ht
    change t • z ∈ U
    rwa [ht, zero_smul]
  obtain ⟨_, _, ha, -, ha0, hd, had⟩ :=
    generalized_tube_lemma isCompact_singleton hc (hu.preimage continuous_smul) hs
  filter_upwards [ha.mem_nhds (ha0 rfl)] with s hs z hz
  exact hU (had (a := (s,z)) ⟨hs, hd hz⟩)

variable {F : Type f} [NontriviallyNormedField F] {Y : Type y} [NormedAddCommGroup Y]
    [NormedSpace F Y] {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {e : OpenPartialHomeomorph Y G}

private theorem estimate (he : Generic.ChartAddition F e) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ q : G × Y in 𝓝 (1, 0), q.2 ∈ e.source ∧ q.1 ∈ e.target ∧
      q.1 * e q.2 ∈ e.target ∧
      ‖e.symm (q.1 * e q.2) - (e.symm q.1 + q.2)‖ ≤ c * ‖q.2‖ := by
  obtain ⟨h0, h1, hd⟩ := he
  have ht : (1 : G) ∈ e.target := h1 ▸ e.map_source h0
  have hi : e.symm 1 = 0 := by rw [← h1, e.left_inv h0]
  have hg : Tendsto (fun q : G × Y => q.1) (𝓝 (1,0)) (𝓝 1) := continuous_fst.tendsto _
  have hy : Tendsto (fun q : G × Y => q.2) (𝓝 (1,0)) (𝓝 0) := continuous_snd.tendsto _
  have hlog : Tendsto (fun q : G × Y => e.symm q.1) (𝓝 (1,0)) (𝓝 0) := by
    simpa only [hi, Function.comp_def] using (e.continuousAt_symm ht).tendsto.comp hg
  have hmul : Tendsto (fun q : G × Y => q.1 * e q.2) (𝓝 (1,0)) (𝓝 1) := by
    simpa only [h1, mul_one, Function.comp_def] using hg.mul ((e.continuousAt h0).tendsto.comp hy)
  have hp : Tendsto (fun q : G × Y => ((e.symm q.1, q.2), (e.symm q.1, (0 : Y))))
      (𝓝 (1, 0)) (𝓝 ((0 : Y × Y), 0)) :=
    (hlog.prodMk_nhds hy).prodMk_nhds (hlog.prodMk_nhds tendsto_const_nhds)
  filter_upwards [hy.eventually (e.open_source.mem_nhds h0), hg.eventually (e.open_target.mem_nhds ht),
    hmul.eventually (e.open_target.mem_nhds ht), hp.eventually (hd.isLittleO.def hc)]
    with q hq hq' hmul' hb
  refine ⟨hq, hq', hmul', ?_⟩
  simpa [e.right_inv hq', h1, Prod.norm_def] using hb

private theorem endpoints (he : Generic.ChartAddition F e) {c : ℝ} (hc : 0 < c) :
    ∃ D ∈ 𝓝 (1 : G), ∃ B ∈ 𝓝 (0 : Y), ∀ v ∈ B, v ∈ e.source ∧
      ∀ h : G, h ∈ D ∨ h * e v ∈ D → h ∈ e.target ∧ h * e v ∈ e.target ∧
        ‖e.symm (h * e v) - (e.symm h + v)‖ ≤ c * ‖v‖ := by
  have hg : Tendsto (fun q : G × Y => q.1) (𝓝 (1,0)) (𝓝 1) := continuous_fst.tendsto _
  have hy : Tendsto (fun q : G × Y => q.2) (𝓝 (1,0)) (𝓝 0) := continuous_snd.tendsto _
  have hinv : Tendsto (fun q : G × Y => q.1 * (e q.2)⁻¹) (𝓝 (1,0)) (𝓝 1) := by
    simpa only [he.2.1, inv_one, mul_one, Function.comp_def] using
      hg.mul ((e.continuousAt he.1).tendsto.comp hy).inv
  have h := estimate he hc
  obtain ⟨D, hd, B, hb, hdb⟩ := mem_nhds_prod_iff.mp (h.and ((hinv.prodMk_nhds hy).eventually h))
  refine ⟨D, hd, B, hb, ?_⟩
  intro v hv
  refine ⟨(hdb (a := (1, v)) ⟨mem_of_mem_nhds hd, hv⟩).1.1, ?_⟩
  rintro g (hg | hg)
  · exact (hdb (a := (g, v)) ⟨hg, hv⟩).1.2
  · simpa only [mul_inv_cancel_right] using (hdb (a := (g * e v, v)) ⟨hg, hv⟩).2.2

end MixedChart

/-- A uniform first-order estimate for right translations by a shrinking compact set. -/
theorem mixedChart : MixedChartStatement.{g,y,f} := by
  intro F _ Y _ _ G _ _ _ e he
  refine ⟨he.1, he.2.1, ?_⟩
  intro L hl U hu
  obtain ⟨r, hr, hU⟩ := Metric.mem_nhds_iff.mp hu
  obtain ⟨R, hR⟩ := hl.isBounded.exists_norm_le
  let C := max R 0 + 1
  have hC : 0 < C := by unfold C; positivity
  have hc : 0 < r / C := div_pos hr hC
  obtain ⟨D, hd, B, hb, hest⟩ := MixedChart.endpoints he hc
  refine ⟨D, hd, {s : F | ∀ z ∈ L, s • z ∈ B}, MixedChart.shrink hl hb, ?_⟩
  intro s hs z hz
  obtain ⟨hsrc, hprod⟩ := hest (s • z) (hs z hz)
  refine ⟨hsrc, ?_⟩
  intro g hg
  obtain ⟨hgt, hgt', hbound⟩ := hprod g hg
  let v := e.symm (g * e (s • z)) - (e.symm g + s • z)
  refine ⟨hgt, hgt', s⁻¹ • v, hU ?_, ?_⟩
  · have hs0 : 0 < ‖(s : F)‖ := norm_pos_iff.mpr s.ne_zero
    have hzC : ‖z‖ < C := (hR z hz).trans_lt
      ((le_max_left R 0).trans_lt (lt_add_one _))
    rw [Metric.mem_ball, dist_zero_right, Units.smul_def, norm_smul, Units.val_inv_eq_inv_val,
      norm_inv, inv_mul_lt_iff₀ hs0]
    apply lt_of_le_of_lt hbound
    rw [Units.smul_def, norm_smul, mul_left_comm]
    exact mul_lt_mul_of_pos_left ((mul_lt_mul_of_pos_left hzC hc).trans_eq
      (div_mul_cancel₀ r hC.ne')) hs0
  · rw [smul_inv_smul]
    exact (add_sub_cancel _ _).symm

end Langlands.Endoscopy.Tempered
