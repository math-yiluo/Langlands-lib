import Langlands.Endoscopy.Generic.ChartVolume
import Langlands.Analysis.Local.StrictDerivativeBallChart
import Mathlib.Topology.Algebra.Semigroup

/-! # Local volume preservation on small ultrametric balls -/

noncomputable section
open scoped NNReal ENNReal Topology Classical
namespace Langlands.Endoscopy.Generic
open Filter MeasureTheory MeasureTheory.Measure Metric Set TopologicalSpace HarmonicAnalysis
universe g

section
variable {V : Type} [NormedAddCommGroup V] [IsUltrametricDist V] [ProperSpace V]
    {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [SecondCountableTopology G]

omit [SecondCountableTopology G] in
private theorem inverse_mem {H : Set G} (hc : IsCompact H) (h₁ : (1 : G) ∈ H)
    (hm : ∀ x ∈ H, ∀ y ∈ H, x * y ∈ H) {x : G} (hx : x ∈ H) : x⁻¹ ∈ H := by
  have hm' : ∀ a ∈ (x * ·) '' H, ∀ b ∈ (x * ·) '' H, a * b ∈ (x * ·) '' H := by
    rintro _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩
    exact ⟨y * (x * z), hm _ hy _ (hm _ hx _ hz), (mul_assoc _ _ _).symm⟩
  obtain ⟨_, ⟨y, hy, rfl⟩, h⟩ := exists_idempotent_in_compact_subsemigroup
    (fun r : G => continuous_mul_const r) _ (Set.Nonempty.image _ ⟨1, h₁⟩)
      (hc.image (continuous_const_mul x)) hm'
  have he : x * y = 1 := mul_left_cancel (h.trans (mul_one _).symm)
  rwa [inv_eq_of_mul_eq_one_right he]

private theorem translation {r : ℝ} (hr : 0 < r) [MeasurableSpace V] (μ : Measure V) [μ.IsAddHaarMeasure]
    [BorelSpace V] (f : V → V) (hf : f 0 ∈ closedBall (0 : V) r)
    {c : ℝ≥0} (hc : c < 1)
    (hl : LipschitzOnWith c (fun x => f x - x) (closedBall (0 : V) r)) :
    let B := closedBall (0 : V) r
    MapsTo f B B ∧ ∀ K ⊆ B, IsCompact K → μ (f ⁻¹' K ∩ B) = μ K := by
  intro B
  let v := B.piecewise (fun x => f x - x) 0
  have hv : ∀ x ∈ B, v x = f x - x := fun x hx => Set.piecewise_eq_of_mem _ _ _ hx
  have hB : IsClopen B := ⟨isClosed_closedBall, IsUltrametricDist.isOpen_closedBall _ hr.ne'⟩
  have hv' : LipschitzOnWith c v B := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw [hv x hx, hv y hy]
    exact hl.dist_le_mul x hx y hy
  have hcv : Continuous v := by
    apply continuous_piecewise
    · simp [hB.frontier_eq]
    · rw [hB.isClosed.closure_eq]
      exact hl.continuousOn
    · exact continuous_zero.continuousOn
  have hv₀ : 0 + v 0 = f 0 := by rw [hv 0 (mem_closedBall_self hr.le), sub_zero, zero_add]
  have hmap := map_closedBall_add_perturbation μ 0 hr.le hv' hc hcv
  rw [hv₀, ← IsUltrametricDist.closedBall_eq_of_mem hf] at hmap
  constructor
  · intro x hx
    have hdist : dist (v x) (v 0) ≤ r := by
      refine (hv'.dist_le_mul x hx 0 (mem_closedBall_self hr.le)).trans ?_
      exact (mul_le_of_le_one_left dist_nonneg (by exact_mod_cast hc.le)).trans hx
    have hx' : dist (x + v x) (0 + v 0) ≤ r := by
      rw [dist_eq_norm, add_sub_add_comm]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le
        (by rwa [← dist_eq_norm]) (by rwa [← dist_eq_norm]))
    rw [hv₀, hv x hx, add_sub_cancel] at hx'
    change f x ∈ closedBall 0 r
    rw [IsUltrametricDist.closedBall_eq_of_mem hf]
    exact hx'
  · intro K hK hk
    have he := congrArg (fun ν : Measure V => ν K) hmap
    have hcont : Continuous (fun x => x + v x) := continuous_id.add hcv
    change (μ.restrict B).map (fun x => x + v x) K = μ.restrict B K at he
    rw [Measure.map_apply hcont.measurable hk.measurableSet,
      Measure.restrict_apply (hcont.measurable hk.measurableSet),
      Measure.restrict_apply hk.measurableSet, inter_eq_left.mpr hK] at he
    rw [← he]
    congr 1
    ext x
    by_cases hx : x ∈ B <;> simp [hx, hv]
end

section
variable {V : Type} [NormedAddCommGroup V] [IsUltrametricDist V] [ProperSpace V]
    {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [SecondCountableTopology G]

private theorem volume_of_translations (e : OpenPartialHomeomorph V G) (h0 : e 0 = 1)
    {r : ℝ} (hr : 0 < r) (B : Set V) (hB : B = closedBall 0 r) (hs : B ⊆ e.source)
    (hm : ∀ x ∈ B, ∀ y ∈ B, e x * e y ∈ e.target)
    {c : ℝ≥0} (hc : c < 1) (hl : ∀ y ∈ B,
      LipschitzOnWith c (fun x => e.symm (e x * e y) - x) B) : LocalHaarChart e := by
  let := borel V
  have : BorelSpace V := ⟨rfl⟩
  let := borel G
  have : BorelSpace G := ⟨rfl⟩
  have hBc : IsCompact B := hB ▸ isCompact_closedBall _ _
  have hBo : IsOpen B := by rw [hB]; exact IsUltrametricDist.isOpen_closedBall _ hr.ne'
  have h₀ : (0 : V) ∈ B := hB ▸ mem_closedBall_self hr.le
  let H := e '' B
  have hHc : IsCompact H := hBc.image_of_continuousOn (e.continuousOn.mono hs)
  have hHo : IsOpen H := e.isOpen_image_of_subset_source hBo hs
  have h₁ : (1 : G) ∈ H := ⟨0, h₀, h0⟩
  let D : PositiveCompacts V := ⟨⟨B, hBc⟩, by rw [hBo.interior_eq]; exact ⟨0, h₀⟩⟩
  let E : PositiveCompacts G := ⟨⟨H, hHc⟩, by rw [hHo.interior_eq]; exact ⟨1, h₁⟩⟩
  let μ := addHaarMeasure D
  let ν := haarMeasure E
  have hμ : μ B = 1 := addHaarMeasure_self
  have hν : ν H = 1 := haarMeasure_self
  let P := fun (y x : V) => e.symm (e x * e y)
  have hP (y : V) (hy : y ∈ B) : MapsTo (P y) B B ∧
      ∀ K ⊆ B, IsCompact K → μ (P y ⁻¹' K ∩ B) = μ K := by
    have hzero : P y 0 ∈ B := by simpa only [P, h0, one_mul, e.left_inv (hs hy)] using hy
    have hL := hl y hy
    rw [hB] at hzero hL ⊢
    exact translation hr μ (P y) hzero hc hL
  have hprod : ∀ x ∈ H, ∀ y ∈ H, x * y ∈ H := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact ⟨P y x, (hP y hy).1 hx, e.right_inv (hm x hx y hy)⟩
  refine ⟨μ, inferInstance, ν, inferInstance, B, hBo.mem_nhds h₀, ?_⟩
  intro K hK hk
  have hk' := hk.image_of_continuousOn (e.continuousOn.mono (hK.trans hs))
  refine ⟨hk', ?_⟩
  let f := B.piecewise (e : V → G) 1
  have hfx : ∀ x ∈ B, f x = e x := fun x hx => piecewise_eq_of_mem _ _ _ hx
  have hf : Continuous f := by
    apply continuous_piecewise
    · simp [(show IsClopen B from ⟨hBc.isClosed, hBo⟩).frontier_eq]
    · rw [hBc.isClosed.closure_eq]
      exact e.continuousOn.mono hs
    · exact continuous_one.continuousOn
  let A := (fun p : V × G => f p.1 * p.2) ⁻¹' (e '' K)
  have ha : MeasurableSet A := ((hf.comp continuous_fst).mul continuous_snd).measurable hk'.measurableSet
  have hleft : (μ.restrict B).prod (ν.restrict H) A = ν (e '' K) := by
    rw [Measure.prod_apply ha]
    calc
      _ = ∫⁻ _ in B, ν (e '' K) ∂μ := by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem hBo.measurableSet] with x hx
        change ν.restrict H ((f x * ·) ⁻¹' (e '' K)) = _
        rw [hfx x hx, Measure.restrict_apply ((measurable_const_mul _) hk'.measurableSet)]
        have hi : (e x * ·) ⁻¹' (e '' K) ⊆ H := by
          intro g hg
          have hh : e x * g ∈ H := Set.image_mono hK hg
          simpa only [inv_mul_cancel_left] using
            hprod _ (inverse_mem hHc h₁ hprod (show e x ∈ H from ⟨x, hx, rfl⟩)) _ hh
        rw [inter_eq_left.mpr hi, measure_preimage_mul]
      _ = _ := by rw [setLIntegral_const, hμ, mul_one]
  rw [← hleft, Measure.prod_apply_symm ha]
  calc
    _ = ∫⁻ _ in H, μ K ∂ν := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem hHo.measurableSet] with g hg
      obtain ⟨y, hy, rfl⟩ := hg
      change μ.restrict B ((fun x => f x * e y) ⁻¹' (e '' K)) = _
      have hm' : Continuous (fun x => f x * e y) := hf.mul continuous_const
      rw [Measure.restrict_apply (hm'.measurable hk'.measurableSet),
        ← (hP y hy).2 K hK hk]
      congr 1
      ext x
      by_cases hx : x ∈ B
      · simp only [mem_inter_iff, mem_preimage, hx, and_true, hfx x hx]
        constructor
        · rintro ⟨z, hz, he⟩
          change e.symm (e x * e y) ∈ K
          rwa [← he, e.left_inv (hs (hK hz))]
        · exact fun h => ⟨P y x, h, e.right_inv (hm x hx y hy)⟩
      · simp [hx]
    _ = _ := by rw [setLIntegral_const, hν, mul_one]
end

/-- On a sufficiently small ball right translations are perturbations of
the identity with error of Lipschitz constant strictly less than one. -/
theorem chartVolume : ChartVolumeStatement := by
  intro F _ V _ _ _ _ G _ _ _ _ _ e hs h₀ hd
  let c : ℝ≥0 := 1 / 2
  have hc : c < 1 := by norm_num [c]
  have hc' : 0 < c := by norm_num [c]
  obtain ⟨U, hU, h⟩ := hd.approximates_deriv_on_nhds (Or.inr hc')
  let f := fun p : V × V => e.symm (e p.1 * e p.2) - (p.1 + p.2)
  have hl : LipschitzOnWith c f U := by
    rw [← sub_zero f]
    exact h.lipschitzOnWith
  have he : ContinuousAt e (0 : V) := e.continuousAt hs
  have hm : ContinuousAt (fun p : V × V => e p.1 * e p.2) 0 :=
    (he.comp (f := Prod.fst) (x := (0 : V × V)) continuousAt_fst).mul
      (he.comp (f := Prod.snd) (x := (0 : V × V)) continuousAt_snd)
  have ht : {p : V × V | e p.1 * e p.2 ∈ e.target} ∈ 𝓝 0 := by
    apply hm.tendsto
    apply e.open_target.mem_nhds
    simpa only [Prod.fst_zero, Prod.snd_zero, h₀, mul_one] using e.map_source hs
  have hsrc : {p : V × V | p.1 ∈ e.source} ∈ 𝓝 0 :=
    continuousAt_fst (e.open_source.mem_nhds hs)
  obtain ⟨r, hr, hr'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem hU (inter_mem hsrc ht))
  let B := closedBall (0 : V) r
  have hB : ∀ x ∈ B, ∀ y ∈ B, (x,y) ∈ U ∩
      ({p : V × V | p.1 ∈ e.source} ∩ {p : V × V | e p.1 * e p.2 ∈ e.target}) := by
    intro x hx y hy
    apply hr'
    rw [mem_closedBall, Prod.dist_eq]
    exact max_le hx hy
  refine volume_of_translations e h₀ hr B rfl (fun x hx => (hB x hx x hx).2.1)
    (fun x hx y hy => (hB x hx y hy).2.2) hc ?_
  intro y hy
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx z hz
  have hh := hl.dist_le_mul (x,y) (hB x hx y hy).1 (z,y) (hB z hz y hy).1
  dsimp only [f] at hh
  rwa [← sub_sub, ← sub_sub, dist_sub_right, Prod.dist_eq, dist_self, max_eq_left dist_nonneg] at hh

end Langlands.Endoscopy.Generic
