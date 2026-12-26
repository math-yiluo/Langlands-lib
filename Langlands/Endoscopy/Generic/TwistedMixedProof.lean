import Langlands.Endoscopy.Generic.TwistedMixed
import Langlands.Endoscopy.Tempered.MixedChartProof

/-! # The two-chart estimate for both endpoints -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open Filter Tempered
open scoped _root_.Topology

universe g y f
namespace TwistedMixed

variable {F : Type f} [NontriviallyNormedField F] {Y : Type y} [NormedAddCommGroup Y]
    [NormedSpace F Y] {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {b e : OpenPartialHomeomorph Y G}

private def FirstOrder (F : Type f) [NontriviallyNormedField F] {Y : Type y}
    [NormedAddCommGroup Y] [NormedSpace F Y] {G : Type g} [Group G] [TopologicalSpace G]
    (b e : OpenPartialHomeomorph Y G) : Prop :=
  0 ∈ b.source ∧ b 0 = 1 ∧ 0 ∈ e.source ∧ e 0 = 1 ∧
  HasStrictFDerivAt (fun p : Y × Y => b.symm (b p.1 * e p.2) - (p.1 + p.2))
    (0 : (Y × Y) →L[F] Y) 0

private theorem estimate (he : FirstOrder F b e) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ q : G × Y in 𝓝 (1, 0), q.2 ∈ e.source ∧ q.1 ∈ b.target ∧
      q.1 * e q.2 ∈ b.target ∧
      ‖b.symm (q.1 * e q.2) - (b.symm q.1 + q.2)‖ ≤ c * ‖q.2‖ := by
  obtain ⟨hb0, hb1, h0, h1, hd⟩ := he
  have ht : (1 : G) ∈ b.target := hb1 ▸ b.map_source hb0
  have hi : b.symm 1 = 0 := by rw [← hb1, b.left_inv hb0]
  have hg : Tendsto (fun q : G × Y => q.1) (𝓝 (1,0)) (𝓝 1) := continuous_fst.tendsto _
  have hy : Tendsto (fun q : G × Y => q.2) (𝓝 (1,0)) (𝓝 0) := continuous_snd.tendsto _
  have hlog : Tendsto (fun q : G × Y => b.symm q.1) (𝓝 (1,0)) (𝓝 0) := by
    simpa only [hi, Function.comp_def] using (b.continuousAt_symm ht).tendsto.comp hg
  have hmul : Tendsto (fun q : G × Y => q.1 * e q.2) (𝓝 (1,0)) (𝓝 1) := by
    simpa only [h1, mul_one, Function.comp_def] using hg.mul ((e.continuousAt h0).tendsto.comp hy)
  have hp : Tendsto (fun q : G × Y => ((b.symm q.1, q.2), (b.symm q.1, (0 : Y))))
      (𝓝 (1, 0)) (𝓝 ((0 : Y × Y), 0)) :=
    (hlog.prodMk_nhds hy).prodMk_nhds (hlog.prodMk_nhds tendsto_const_nhds)
  filter_upwards [hy.eventually (e.open_source.mem_nhds h0), hg.eventually (b.open_target.mem_nhds ht),
    hmul.eventually (b.open_target.mem_nhds ht), hp.eventually (hd.isLittleO.def hc)]
    with q hq hq' hmul' hb
  refine ⟨hq, hq', hmul', ?_⟩
  simpa [b.right_inv hq', h1, Prod.norm_def] using hb

private theorem endpoints (he : FirstOrder F b e) {c : ℝ} (hc : 0 < c) :
    ∃ D ∈ 𝓝 (1 : G), ∃ B ∈ 𝓝 (0 : Y), ∀ v ∈ B, v ∈ e.source ∧
      ∀ h : G, h ∈ D ∨ h * e v ∈ D → h ∈ b.target ∧ h * e v ∈ b.target ∧
        ‖b.symm (h * e v) - (b.symm h + v)‖ ≤ c * ‖v‖ := by
  have hg : Tendsto (fun q : G × Y => q.1) (𝓝 (1,0)) (𝓝 1) := continuous_fst.tendsto _
  have hy : Tendsto (fun q : G × Y => q.2) (𝓝 (1,0)) (𝓝 0) := continuous_snd.tendsto _
  have hinv : Tendsto (fun q : G × Y => q.1 * (e q.2)⁻¹) (𝓝 (1,0)) (𝓝 1) := by
    simpa only [he.2.2.2.1, inv_one, mul_one, Function.comp_def] using
      hg.mul ((e.continuousAt he.2.2.1).tendsto.comp hy).inv
  have h := estimate he hc
  obtain ⟨D, hd, B, hb, hdb⟩ := mem_nhds_prod_iff.mp (h.and ((hinv.prodMk_nhds hy).eventually h))
  refine ⟨D, hd, B, hb, ?_⟩
  intro v hv
  refine ⟨(hdb (a := (1, v)) ⟨mem_of_mem_nhds hd, hv⟩).1.1, ?_⟩
  rintro g (hg | hg)
  · exact (hdb (a := (g, v)) ⟨hg, hv⟩).1.2
  · simpa only [mul_inv_cancel_right] using (hdb (a := (g * e v, v)) ⟨hg, hv⟩).2.2

end TwistedMixed

/-- A uniform first-order estimate for right translations by a shrinking compact set. -/
theorem twistedMixed : TwistedMixedStatement.{g,y,f} := by
  intro F _ Y _ _ G _ _ _ b e hb0 hb1 he0 he1 hdif
  refine ⟨hb0, hb1, he0, he1, ?_⟩
  intro L hl U hu
  obtain ⟨r, hr, hU⟩ := Metric.mem_nhds_iff.mp hu
  obtain ⟨R, hR⟩ := hl.isBounded.exists_norm_le
  let C := max R 0 + 1
  have hC : 0 < C := by unfold C; positivity
  have hc : 0 < r / C := div_pos hr hC
  obtain ⟨D, hd, B, hb, hest⟩ := TwistedMixed.endpoints
    (F := F) (e := e) (b := b) ⟨hb0,hb1,he0,he1,hdif⟩ hc
  refine ⟨D, hd, {s : F | ∀ z ∈ L, s • z ∈ B}, MixedChart.shrink hl hb, ?_⟩
  intro s hs z hz
  obtain ⟨hsrc, hprod⟩ := hest (s • z) (hs z hz)
  refine ⟨hsrc, ?_⟩
  intro g hg
  obtain ⟨hgt, hgt', hbound⟩ := hprod g hg
  let v := b.symm (g * e (s • z)) - (b.symm g + s • z)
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

end Langlands.Endoscopy.Generic
