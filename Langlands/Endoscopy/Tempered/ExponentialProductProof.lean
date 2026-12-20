import Langlands.Endoscopy.Tempered.ExponentialProductStatement

/-! # A uniform cubic error bound for products of exponentials -/

noncomputable section
open scoped Topology
namespace Langlands.Endoscopy.Tempered
open Filter NormedSpace HarmonicAnalysis.UnitConjugation

universe f g y v

namespace ExponentialProduct

variable {A : Type v} [NormedRing A] [IsUltrametricDist A]

private theorem plus {u v : A} {r : ℝ} (hu : ‖u‖ ≤ r) (hv : ‖v‖ ≤ r) :
    ‖u + v‖ ≤ r := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hu hv)

private theorem minus {u v : A} {r : ℝ} (hu : ‖u‖ ≤ r) (hv : ‖v‖ ≤ r) :
    ‖u - v‖ ≤ r := by
  rw [sub_eq_add_neg]
  exact plus hu (by rwa [norm_neg])

omit [IsUltrametricDist A] in
private theorem times {u v : A} {r s : ℝ} (hu : ‖u‖ ≤ r) (hv : ‖v‖ ≤ s) :
    ‖u * v‖ ≤ r * s :=
  (norm_mul_le u v).trans (mul_le_mul hu hv (norm_nonneg _) ((norm_nonneg _).trans hu))

variable (F : Type f) [NontriviallyNormedField F] [CharZero F] [NormedAlgebra F A]

private structure Bounds (D : ℝ) (x : A) : Prop where
  disk : x ∈ Metric.eball 0 (expSeries F A).radius
  linear : ‖exp x - 1‖ = ‖x‖
  quad : ‖exp x - (1 + x)‖ ≤ D * ‖x‖ ^ 2
  cubic : ‖exp x - (1 + x + (2 : F)⁻¹ • x ^ 2)‖ ≤ D * ‖x‖ ^ 3

private theorem bounds [IsUltrametricDist F] [CompleteSpace A] :
    ∃ D : ℝ, 1 ≤ D ∧ ‖(2 : F)⁻¹‖ ≤ D ∧ ∀ᶠ x : A in 𝓝 0, Bounds F D x := by
  have hpos : 0 < (expSeries F A).radius := exponentialPositiveRadius F A
  have hf := hasFPowerSeriesAt_exp_zero_of_radius_pos hpos
  obtain ⟨a, ha⟩ := (hf.isBigO_sub_partialSum_pow 2).bound
  obtain ⟨b, hb⟩ := (hf.isBigO_sub_partialSum_pow 3).bound
  let D := max (max 1 ‖(2 : F)⁻¹‖) (max a b)
  have hD : 1 ≤ D := (le_max_left _ _).trans (le_max_left _ _)
  have haD : a ≤ D := (le_max_left _ _).trans (le_max_right _ _)
  have hbD : b ≤ D := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨D, hD, (le_max_right _ _).trans (le_max_left _ _), ?_⟩
  have ht : ∀ᶠ x : A in 𝓝 0, D * ‖x‖ < 1 :=
    (continuousAt_const.mul continuousAt_id.norm).eventually (gt_mem_nhds (by simp))
  filter_upwards [ha, hb, ht, Metric.eball_mem_nhds (0 : A) hpos] with x hx hy hx' hd
  have h2 : ‖exp x - (1 + x)‖ ≤ D * ‖x‖ ^ 2 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right haD (sq_nonneg ‖x‖))
    simpa [FormalMultilinearSeries.partialSum, Finset.sum_range_succ, expSeries_apply_eq] using hx
  have h3 : ‖exp x - (1 + x + (2 : F)⁻¹ • x ^ 2)‖ ≤ D * ‖x‖ ^ 3 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hbD (pow_nonneg (norm_nonneg _) 3))
    simpa [FormalMultilinearSeries.partialSum, Finset.sum_range_succ, expSeries_apply_eq,
      Nat.factorial] using hy
  refine ⟨hd, ?_, h2, h3⟩
  by_cases h0 : x = 0
  · simp [h0]
  have he : ‖exp x - (1 + x)‖ < ‖x‖ := by
    apply h2.trans_lt
    rw [sq, ← mul_assoc]
    exact mul_lt_of_lt_one_left (norm_pos_iff.mpr h0) hx'
  rw [show exp x - 1 = exp x - (1 + x) + x by abel,
    IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm he.ne, max_eq_right he.le]

omit [IsUltrametricDist A] in
private theorem residual {x y w : A} (he : exp w = exp x * exp y) :
    w - (x + y + (2 : F)⁻¹ • (x * y - y * x)) =
      (exp x - (1 + x + (2 : F)⁻¹ • x ^ 2) + (exp y - (1 + y + (2 : F)⁻¹ • y ^ 2)) -
        (exp w - (1 + w + (2 : F)⁻¹ • w ^ 2))) +
      ((exp x - (1 + x)) * (exp y - 1) + x * (exp y - (1 + y))) -
      (2 : F)⁻¹ • ((w - (x + y)) * w + (x + y) * (w - (x + y))) := by
  have hxy : (2 : F)⁻¹ • (x * y - y * x) = x * y - (2 : F)⁻¹ • (x * y + y * x) := by
    rw [eq_sub_iff_add_eq, ← smul_add,
      show x * y - y * x + (x * y + y * x) = (2 : F) • (x * y) by rw [two_smul]; abel,
      inv_smul_smul₀ (two_ne_zero : (2 : F) ≠ 0)]
  rw [hxy, he]
  simp only [sq, add_mul, mul_add, sub_mul, mul_sub, one_mul, mul_one, smul_add, smul_sub]
  abel

private theorem estimate {D r : ℝ} (hD : 1 ≤ D) (h2 : ‖(2 : F)⁻¹‖ ≤ D)
    (hr : 0 < r) (hr1 : r ≤ 1) {x y w : A} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r)
    (bx : Bounds F D x) (by' : Bounds F D y) (bw : Bounds F D w)
    (he : exp w = exp x * exp y) :
    ‖w‖ ≤ r ∧ ‖w - (x + y + (2 : F)⁻¹ • (x * y - y * x))‖ ≤ D ^ 2 * r ^ 3 := by
  have hD0 : 0 < D := zero_lt_one.trans_le hD
  have hex := bx.linear.trans_le hx
  have hey := by'.linear.trans_le hy
  have hprod : ‖(exp x - 1) * (exp y - 1)‖ ≤ r ^ 2 := by
    rw [sq]
    exact times hex hey
  have hw : ‖w‖ ≤ r := by
    rw [← bw.linear, he, show exp x * exp y - 1 =
        (exp x - 1) + (exp y - 1) + (exp x - 1) * (exp y - 1) by
          simp only [sub_mul, mul_sub, mul_one, one_mul]; abel]
    exact plus (plus hex hey) (hprod.trans (by rw [sq]; exact mul_le_of_le_one_right hr.le hr1))
  have hquad {z : A} (h : ‖z‖ ≤ r) (hz : Bounds F D z) : ‖exp z - (1 + z)‖ ≤ D * r ^ 2 :=
    hz.quad.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h 2) hD0.le)
  have hsq : ‖w - (x + y)‖ ≤ D * r ^ 2 := by
    rw [show w - (x + y) = exp x - (1 + x) + (exp y - (1 + y)) +
        (exp x - 1) * (exp y - 1) - (exp w - (1 + w)) by
          rw [he]; simp only [sub_mul, mul_sub, mul_one, one_mul]; abel]
    exact minus (plus (plus (hquad hx bx) (hquad hy by'))
      (hprod.trans (le_mul_of_one_le_left (sq_nonneg _) hD))) (hquad hw bw)
  have hsmall : D * r ^ 3 ≤ D ^ 2 * r ^ 3 := by
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [sq]
    exact le_mul_of_one_le_left hD0.le hD
  have hcub {z : A} (h : ‖z‖ ≤ r) (hz : Bounds F D z) :
      ‖exp z - (1 + z + (2 : F)⁻¹ • z ^ 2)‖ ≤ D ^ 2 * r ^ 3 :=
    hz.cubic.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h 3)
      hD0.le).trans hsmall)
  have hl : D * r ^ 2 * r = D * r ^ 3 := by ring
  have ht : r * (D * r ^ 2) = D * r ^ 3 := by ring
  refine ⟨hw, ?_⟩
  rw [residual F he]
  apply minus
  · exact plus (minus (plus (hcub hx bx) (hcub hy by')) (hcub hw bw))
      (plus ((times (hquad hx bx) hey).trans (hl.trans_le hsmall))
        ((times hx (hquad hy by')).trans (ht.trans_le hsmall)))
  · rw [norm_smul, show D ^ 2 * r ^ 3 = D * (D * r ^ 3) by ring]
    exact mul_le_mul h2
      (plus ((times hsq hw).trans hl.le) ((times (plus hx hy) hsq).trans ht.le))
      (norm_nonneg _) hD0.le

variable {Y : Type y} [AddCommGroup Y] [TopologicalSpace Y] {i : Y →+ A}

omit [TopologicalSpace Y] in
theorem mem_chartBall {r : ℝ} (hr : 0 ≤ r) {x : Y} :
    x ∈ chartBall i r ↔ ‖i x‖ ≤ r := by
  change ‖i x‖ ≤ max r 0 ↔ _
  rw [max_eq_left hr]

theorem eventually_subset (hi : Topology.IsEmbedding i) {s : Set Y} (hs : s ∈ 𝓝 0) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), (chartBall i r : Set Y) ⊆ s := by
  rw [hi.isInducing.nhds_eq_comap, map_zero, mem_comap] at hs
  obtain ⟨t, ht, hts⟩ := hs
  obtain ⟨ε, hε, hεt⟩ := Metric.nhds_basis_closedBall.mem_iff.mp ht
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hε)]
    with r hr hrε
  intro x hx
  apply hts
  apply hεt
  rw [Metric.mem_closedBall, dist_zero_right]
  exact ((mem_chartBall (le_of_lt (show 0 < r from hr))).mp hx).trans
    (le_of_lt (show r < ε from hrε))

variable {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

private theorem local_product (e : OpenPartialHomeomorph Y G) (he : 0 ∈ e.source)
    (he0 : e 0 = 1) {T : Set Y} (hT : T ∈ 𝓝 0) :
    ∃ V ∈ 𝓝 (0 : Y), V ⊆ T ∧ ∀ x ∈ V, ∀ y ∈ V, ∃ w ∈ T, e w = e x * e y := by
  let f (z : Y × Y) := e z.1 * e z.2
  have hf : ContinuousAt f ((0 : Y), (0 : Y)) :=
    ((e.continuousAt he).comp (f := Prod.fst) (x := ((0 : Y), (0 : Y))) continuousAt_fst).mul
      ((e.continuousAt he).comp (f := Prod.snd) (x := ((0 : Y), (0 : Y))) continuousAt_snd)
  have hf0 : f (0, 0) = e 0 := by simp [f, he0]
  have ht : f (0, 0) ∈ e.target := hf0.symm ▸ e.map_source he
  have h₁ := hf (e.open_target.mem_nhds ht)
  have h₂ : (e.symm ∘ f) ⁻¹' T ∈ 𝓝 ((0 : Y), (0 : Y)) :=
    ((e.symm.continuousAt ht).comp hf) (by rw [Function.comp_apply, hf0, e.left_inv he]; exact hT)
  obtain ⟨U, hU, W, hW, h⟩ := mem_nhds_prod_iff.mp (inter_mem h₁ h₂)
  refine ⟨T ∩ (U ∩ W), inter_mem hT (inter_mem hU hW), Set.inter_subset_left, ?_⟩
  intro x hx y hy
  have hw := h (show (x, y) ∈ U ×ˢ W from ⟨hx.2.1, hy.2.2⟩)
  exact ⟨_, hw.2, e.right_inv hw.1⟩

omit [TopologicalSpace Y] [CharZero F] in
private theorem half_bracket_bound
    {c : Y →+ Y →+ Y} (hc : ∀ x y, i (c x y) = (2 : F)⁻¹ • (i x * i y - i y * i x))
    {D r s : ℝ} (h2 : ‖(2 : F)⁻¹‖ ≤ D)
    {x y : Y} (hx : ‖i x‖ ≤ r) (hy : ‖i y‖ ≤ s) :
    ‖i (c x y)‖ ≤ D * (r * s) := by
  rw [hc, norm_smul]
  exact mul_le_mul h2 (minus (times hx hy) ((times hy hx).trans (mul_comm _ _).le))
    (norm_nonneg _) ((norm_nonneg _).trans h2)

end ExponentialProduct

open ExponentialProduct in
/-- Taylor expansion in the ambient Banach algebra gives simultaneous
quadratic and cubic bounds after restricting to a small chart neighborhood. -/
theorem exponentialProduct : ExponentialProductStatement.{f,g,y,v} := by
  intro F _ _ _ A _ _ _ _ G _ _ _ Y _ _ i ρ e c hi hρ he hrep hc
  obtain ⟨D, hD, h2, hbound⟩ := bounds F (A := A)
  have hD0 := zero_lt_one.trans_le hD
  have he0 : e 0 = 1 := hρ (by rw [hrep _ he, map_zero, exp_zero, map_one])
  let T := e.source ∩ {x | Bounds F D (i x)}
  have hT : T ∈ 𝓝 (0 : Y) := by
    apply inter_mem (e.open_source.mem_nhds he)
    exact hi.continuous.continuousAt (by rw [map_zero]; exact hbound)
  obtain ⟨V, hV, hVT, hp⟩ := local_product e he he0 hT
  refine ⟨D, hD, ?_⟩
  have hsmall : ∀ᶠ r in 𝓝[>] (0 : ℝ), D * r < 1 :=
    ((continuousAt_const.mul continuousAt_id).eventually
      (gt_mem_nhds (by simp))).filter_mono nhdsWithin_le_nhds
  filter_upwards [eventually_subset hi hV, self_mem_nhdsWithin, hsmall,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (zero_lt_one : (0 : ℝ) < 1))]
    with r hsub hpos hrD hr1
  have hr : 0 < r := hpos
  have hs : 0 ≤ D * r ^ 2 := by positivity
  have hj : 0 ≤ D ^ 2 * r ^ 3 := by positivity
  have ht : ∀ x ∈ chartBall i r, x ∈ e.source ∧ Bounds F D (i x) :=
    fun _ hx => hVT (hsub hx)
  refine ⟨fun x hx => (ht x hx).1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨h₁, b₁⟩ := ht x hx
    obtain ⟨h₂, b₂⟩ := ht _ ((chartBall i r).neg_mem hx)
    apply eq_inv_of_mul_eq_one_left
    apply hρ
    rw [map_mul, hrep _ h₂, hrep _ h₁, map_one, ← exp_add_of_commute_of_mem_ball
      (by rw [map_neg]; exact (Commute.refl _).neg_left) b₂.disk b₁.disk,
      map_neg, neg_add_cancel, exp_zero]
  · intro x
    exact hi.injective (by rw [hc, sub_self, smul_zero, map_zero])
  · intro x hx
    apply (mem_chartBall hs).mpr
    apply ((mem_chartBall hj).mp hx).trans
    rw [show D ^ 2 * r ^ 3 = (D * r) * (D * r ^ 2) by ring]
    exact mul_le_of_le_one_left hs hrD.le
  · intro m hm n hn
    rw [mem_chartBall hs, sq]
    exact half_bracket_bound F hc h2 ((mem_chartBall hr.le).mp hm) ((mem_chartBall hr.le).mp hn)
  · intro m hm s hsm
    rw [mem_chartBall hj, show D ^ 2 * r ^ 3 = D * (r * (D * r ^ 2)) by ring]
    exact half_bracket_bound F hc h2 ((mem_chartBall hr.le).mp hm) ((mem_chartBall hs).mp hsm)
  · intro m hm n hn
    obtain ⟨w, ⟨hw, bw⟩, hew⟩ := hp m (hsub hm) n (hsub hn)
    obtain ⟨hm', bm⟩ := ht m hm
    obtain ⟨hn', bn⟩ := ht n hn
    have heq : exp (i w) = exp (i m) * exp (i n) := by
      rw [← hrep w hw, hew, map_mul, hrep m hm', hrep n hn']
    obtain ⟨hw', herr⟩ := estimate F hD h2 hr (le_of_lt (show r < 1 from hr1))
      ((mem_chartBall hr.le).mp hm) ((mem_chartBall hr.le).mp hn) bm bn bw heq
    refine ⟨w, (mem_chartBall hr.le).mpr hw', hew, ?_⟩
    rwa [mem_chartBall hj, map_sub, map_add, map_add, hc]

end Langlands.Endoscopy.Tempered
