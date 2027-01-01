import Langlands.Global.WeightedIdealCount
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Analysis.SpecificLimits.Basic

/-! # A uniform estimate and a limit for weighted ideal counts -/

noncomputable section

open MeasureTheory NumberField NumberField.mixedEmbedding Module Metric Filter
open scoped nonZeroDivisors Pointwise Topology Classical

namespace Langlands.Global.IdealCount

universe u v w

variable {K : Type u} [Field K] [NumberField K] (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)

private theorem absNorm_pos : 0 < (FractionalIdeal.absNorm I.val : ℝ) := by
  exact_mod_cast lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg I.val)
    (Ne.symm (mt FractionalIdeal.absNorm_eq_zero_iff.mp I.ne_zero))

private theorem min_norm {z : mixedSpace K} (hz : z ∈ idealLattice K I) (hz₀ : z ≠ 0) :
    (FractionalIdeal.absNorm I.val : ℝ) ≤ ‖z‖ ^ finrank ℚ K := by
  have hu : mixedEmbedding.norm z ≤ ‖z‖ ^ finrank ℚ K := by
    rw [mixedEmbedding.norm_apply, ← InfinitePlace.sum_mult_eq (K := K), ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_le_prod₀ (fun w _ => pow_nonneg (normAtPlace_nonneg w z) _) ?_
    intro w hw
    apply pow_le_pow_left₀ (normAtPlace_nonneg w z)
    rw [norm_eq_sup'_normAtPlace]
    exact Finset.le_sup' (fun w => normAtPlace w z) hw
  refine le_trans ?_ hu
  obtain ⟨y, hy, rfl⟩ := (mem_idealLattice K I).mp hz
  have hy₀ : y ≠ 0 := fun h => hz₀ (by rw [h, map_zero])
  have hsub : FractionalIdeal.spanSingleton (𝓞 K)⁰ y ≤ I.val :=
    FractionalIdeal.spanSingleton_le_iff_mem.mpr hy
  obtain ⟨J, hJ⟩ := FractionalIdeal.le_one_iff_exists_coeIdeal.mp
    ((mul_le_mul_right hsub I.inv).trans_eq I.inv_val)
  have he : FractionalIdeal.spanSingleton (𝓞 K)⁰ y = I.val * (J : FractionalIdeal (𝓞 K)⁰ K) := by
    rw [hJ, ← mul_assoc, I.val_inv, one_mul]
  have he' : |Algebra.norm ℚ y| = FractionalIdeal.absNorm I.val * (Ideal.absNorm J : ℚ) := by
    rw [← FractionalIdeal.absNorm_span_singleton (𝓞 K), he, map_mul,
      FractionalIdeal.coeIdeal_absNorm]
  have hJ₀ : Ideal.absNorm J ≠ 0 := by
    intro h
    rw [h, Nat.cast_zero, mul_zero, abs_eq_zero, Algebra.norm_eq_zero_iff] at he'
    exact hy₀ he'
  rw [norm_eq_norm, he', Rat.cast_mul, Rat.cast_natCast]
  exact le_mul_of_one_le_right (absNorm_pos I).le (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hJ₀)

private theorem finite_window {r x : ℝ} (hx : 0 < x) :
    (x • closedBall (1 : mixedSpace K) r ∩ idealLattice K I : Set (mixedSpace K)).Finite := by
  rw [smul_closedBall' hx.ne']
  let L := idealLattice K I
  change ((_ : Set (mixedSpace K)) ∩ L.toAddSubgroup).Finite
  have : DiscreteTopology L.toAddSubgroup := (inferInstance : DiscreteTopology L)
  exact Metric.finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete
    Metric.isBounded_closedBall inferInstance

private theorem norm_one_mixed : ‖(1 : mixedSpace K)‖ = 1 := by
  rw [norm_eq_sup'_normAtPlace]
  simp

private theorem pack {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] {A : Set E} (hA : A.Finite) {d x : ℝ} (hd : 0 < d) (hx : 0 < x)
    (hle : d ≤ 2 * x) (hs : ∀ z ∈ A, ‖z‖ ≤ 2 * x)
    (hsep : ∀ z ∈ A, ∀ y ∈ A, z ≠ y → d ≤ dist z y) :
    (Nat.card A : ℝ) * d ^ finrank ℝ E ≤ (9 * x) ^ finrank ℝ E := by
  let _ := hA.fintype
  let B (z : A) := closedBall (z : E) (d / 3)
  have hdis : Pairwise (Function.onFun Disjoint B) := by
    intro z y hzy
    refine Set.disjoint_left.mpr fun b hb hb' => ?_
    have h := hsep z z.property y y.property (Subtype.val_injective.ne hzy)
    have h₁ := mem_closedBall.mp hb
    have h₂ := mem_closedBall.mp hb'
    linarith [dist_triangle_left (z : E) (y : E) b]
  have hU : (⋃ z, B z) ⊆ closedBall (0 : E) (3 * x) := by
    refine Set.iUnion_subset fun z b hb => mem_closedBall_zero_iff.mpr ?_
    have h₁ := mem_closedBall.mp hb
    have h₂ := hs z z.property
    rw [← dist_zero_right] at h₂ ⊢
    linarith [dist_triangle b (z : E) 0]
  have hvol := measureReal_mono (μ := μ) hU (measure_closedBall_lt_top.ne)
  rw [measureReal_iUnion_fintype hdis (fun _ => measurableSet_closedBall)
    (fun _ => measure_closedBall_lt_top.ne)] at hvol
  simp only [B, Measure.addHaar_real_closedBall' μ _ (show 0 ≤ d / 3 by positivity),
    Measure.addHaar_real_closedBall' μ _ (show 0 ≤ 3 * x by positivity),
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, ← Nat.card_eq_fintype_card] at hvol
  have hμ : 0 < μ.real (closedBall (0 : E) 1) := ENNReal.toReal_pos
    (measure_closedBall_pos μ _ one_pos).ne' measure_closedBall_lt_top.ne
  have hh := le_of_mul_le_mul_right hvol hμ
  calc
    _ = (Nat.card A : ℝ) * (d / 3) ^ finrank ℝ E * 3 ^ finrank ℝ E := by
      rw [mul_assoc, ← mul_pow, div_mul_cancel₀ _ (by norm_num : (3 : ℝ) ≠ 0)]
    _ ≤ (3 * x) ^ finrank ℝ E * 3 ^ finrank ℝ E := mul_le_mul_of_nonneg_right hh (by positivity)
    _ = _ := by rw [← mul_pow]; ring_nf

/-- An upper estimate valid independently of the fractional ideal and of the scale. -/
theorem count_le {r x : ℝ} (hr : r < 1) (hx : 0 < x) :
    count I r x ≤ 9 ^ finrank ℚ K * mass I := by
  let A : Set (mixedSpace K) := x • closedBall (1 : mixedSpace K) r ∩ idealLattice K I
  let d := (FractionalIdeal.absNorm I.val : ℝ) ^ (finrank ℚ K : ℝ)⁻¹
  have hd : 0 < d := Real.rpow_pos_of_pos (absNorm_pos I) _
  have hd' : d ^ finrank ℚ K = (FractionalIdeal.absNorm I.val : ℝ) :=
    Real.rpow_inv_natCast_pow (absNorm_pos I).le (finrank_pos.ne')
  have hdle (z : mixedSpace K) (hz : z ∈ idealLattice K I) (hz₀ : z ≠ 0) : d ≤ ‖z‖ := by
    apply le_of_pow_le_pow_left₀ (n := finrank ℚ K) finrank_pos.ne' (norm_nonneg _)
    rw [hd']
    exact min_norm I hz hz₀
  have hA (z : mixedSpace K) (hz : z ∈ A) : z ≠ 0 ∧ ‖z‖ ≤ 2 * x := by
    have h := hz.1
    rw [smul_closedBall' hx.ne', mem_closedBall, Real.norm_of_nonneg hx.le] at h
    have h' : ‖x • (1 : mixedSpace K)‖ = x := by
      rw [_root_.norm_smul, norm_one_mixed, Real.norm_of_nonneg hx.le, mul_one]
    constructor
    · intro h₀
      rw [h₀, dist_zero_left, h'] at h
      exact (mul_lt_of_lt_one_right hx hr).not_ge h
    · rw [← dist_zero_right] at h' ⊢
      linarith [dist_triangle z (x • (1 : mixedSpace K)) 0, mul_lt_of_lt_one_right hx hr]
  change (Nat.card A : ℝ) / _ ≤ _
  rw [mass, ← div_eq_mul_inv, div_le_div_iff₀ (pow_pos hx _) (absNorm_pos I), ← mul_pow]
  rcases A.eq_empty_or_nonempty with h | ⟨z, hz⟩
  · rw [h]; simp only [Nat.card_of_isEmpty, Nat.cast_zero, zero_mul]; positivity
  have hp := pack volume (finite_window I hx (r := r)) hd hx
    ((hdle z hz.2 (hA z hz).1).trans (hA z hz).2) (fun y hy => (hA y hy).2) (by
      intro u hu v hv huv
      rw [dist_eq_norm]
      exact hdle _ ((idealLattice K I).sub_mem hu.2 hv.2) (sub_ne_zero.mpr huv))
  rw [mixedEmbedding.finrank, hd'] at hp
  exact hp

private theorem tendsto_nat_count (r : ℝ) :
    Tendsto (fun n : ℕ => count I r n) atTop (𝓝 (density K r * mass I)) := by
  let e := euclidean.toMixed K
  let L := ZLattice.comap ℝ (idealLattice K I) e.toLinearMap
  let S := closedBall (1 : mixedSpace K) r
  have hs : IsCompact (e ⁻¹' S) := e.toHomeomorph.isCompact_preimage.mpr (isCompact_closedBall _ _)
  have he : MeasurePreserving e := euclidean.volumePreserving_toMixed K
  have hfr : volume (frontier (e ⁻¹' S)) = 0 := by
    rw [← e.isOpenMap.preimage_frontier_eq_frontier_preimage e.continuous,
      he.measure_preimage isClosed_frontier.measurableSet.nullMeasurableSet]
    exact measure_mono_null frontier_closedBall_subset_sphere (Measure.addHaar_sphere volume _ _)
  have h := ZLattice.covolume.tendsto_card_div_pow' L hs.isBounded hs.measurableSet hfr
  have hcov : ZLattice.covolume L volume = ZLattice.covolume (idealLattice K I) volume :=
    ZLattice.covolume_comap (idealLattice K I) volume volume (e := e) he
  rw [euclidean.finrank, hcov, mixedEmbedding.covolume_idealLattice,
    measureReal_def, he.measure_preimage measurableSet_closedBall.nullMeasurableSet] at h
  have hlim : density K r * mass I = volume.real S /
      ((FractionalIdeal.absNorm I.val : ℝ) * 2⁻¹ ^ InfinitePlace.nrComplexPlaces K *
        Real.sqrt |(discr K : ℝ)|) := by
    unfold density mass S
    simp only [div_eq_mul_inv, mul_inv]
    ring
  rw [hlim, measureReal_def]
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : (n : ℝ) ≠ 0 := by positivity
  unfold count
  congr 2
  refine Nat.card_congr <| Equiv.subtypeEquiv (e.toEquiv.trans (Equiv.smulRight hn')) fun z => ?_
  change (e z ∈ S ∧ z ∈ (n : ℝ)⁻¹ • (L : Set _)) ↔
    ((n : ℝ) • e z ∈ (n : ℝ) • S ∧ (n : ℝ) • e z ∈ idealLattice K I)
  rw [Set.smul_mem_smul_set_iff₀ hn', Set.mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero hn'),
    inv_inv, ← map_smul]
  rfl

private theorem window_mono {r s x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (h : x * r + |x - y| ≤ y * s) :
    (x • closedBall (1 : mixedSpace K) r : Set _) ⊆ y • closedBall (1 : mixedSpace K) s := by
  rw [smul_closedBall' hx.ne', smul_closedBall' hy.ne', Real.norm_of_nonneg hx.le,
    Real.norm_of_nonneg hy.le]
  intro z hz
  rw [mem_closedBall] at hz ⊢
  refine (dist_triangle z (x • (1 : mixedSpace K)) (y • 1)).trans ?_
  rw [dist_eq_norm (x • (1 : mixedSpace K)), ← sub_smul, _root_.norm_smul,
    norm_one_mixed, mul_one, Real.norm_eq_abs]
  exact (add_le_add_left hz _).trans h

private theorem tendsto_floor (r : ℝ) :
    Tendsto (fun x : ℝ => (Nat.card ((⌊x⌋₊ : ℝ) • closedBall (1 : mixedSpace K) r ∩
      idealLattice K I : Set (mixedSpace K)) : ℝ) / x ^ finrank ℚ K)
      atTop (𝓝 (density K r * mass I)) := by
  have h := ((tendsto_nat_count I r).comp tendsto_nat_floor_atTop).mul
    (tendsto_nat_floor_div_atTop (R := ℝ) |>.pow (finrank ℚ K))
  rw [one_pow, mul_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hn : (⌊x⌋₊ : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.floor_pos.mpr hx)).ne'
  simp only [Function.comp_apply, count, div_pow, ← mul_div_assoc,
    div_mul_cancel₀ _ (pow_ne_zero _ hn)]

private theorem continuous_density {r : ℝ} (hr : 0 < r) :
    ContinuousAt (fun s => density K s * mass I) r := by
  have h : Continuous (fun s : ℝ => s ^ finrank ℝ (mixedSpace K) *
      volume.real (closedBall (0 : mixedSpace K) 1) /
      ((2 : ℝ)⁻¹ ^ InfinitePlace.nrComplexPlaces K * Real.sqrt |(discr K : ℝ)|) * mass I) := by
    fun_prop
  refine h.continuousAt.congr ?_
  filter_upwards [lt_mem_nhds hr] with s hs
  rw [density, Measure.addHaar_real_closedBall' volume _ hs.le]

/-- Lattice asymptotics for a fixed fractional ideal with real dilations. -/
theorem tendsto_count {r : ℝ} (hr : 0 < r) :
    Tendsto (count I r) atTop (𝓝 (density K r * mass I)) := by
  have hD := (continuous_density I hr).tendsto
  have hq := tendsto_nat_floor_div_atTop (R := ℝ)
  have he : ∀ᶠ x : ℝ in atTop, 0 < x ∧ 0 < (⌊x⌋₊ : ℝ) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    exact ⟨one_pos.trans_le hx, Nat.cast_pos.mpr (Nat.floor_pos.mpr hx)⟩
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨s, hs, hs'⟩ := ((hD.mono_left nhdsWithin_le_nhds).eventually
      (lt_mem_nhds ha) |>.and (self_mem_nhdsWithin (s := Set.Iio r))).exists
    have hslt : s < r := hs'
    have hlim := (hq.mul_const s).add ((hq.sub_const 1).abs)
    simp only [one_mul, sub_self, abs_zero, add_zero] at hlim
    filter_upwards [he, hlim.eventually (gt_mem_nhds hslt),
      (tendsto_floor I s).eventually (lt_mem_nhds hs)] with x hx hl h
    refine lt_of_lt_of_le h (div_le_div_of_nonneg_right ?_ (pow_nonneg hx.1.le _))
    apply Nat.cast_le.mpr
    apply Nat.card_mono (finite_window I hx.1)
    refine Set.inter_subset_inter ?_ (Set.Subset.refl _)
    apply window_mono hx.2 hx.1
    change (⌊x⌋₊ : ℝ) / x * s + |(⌊x⌋₊ : ℝ) / x - 1| < r at hl
    rw [div_mul_eq_mul_div, div_sub_one hx.1.ne', abs_div, abs_of_pos hx.1,
      ← add_div, div_lt_iff₀ hx.1, mul_comm r] at hl
    exact hl.le
  · intro a ha
    obtain ⟨s, hs, hs'⟩ := ((hD.mono_left nhdsWithin_le_nhds).eventually
      (gt_mem_nhds ha) |>.and (self_mem_nhdsWithin (s := Set.Ioi r))).exists
    have hslt : r < s := hs'
    have hlim := ((hq.sub_const 1).abs).const_add r
    have hlim' := hq.mul_const s
    simp only [one_mul, sub_self, abs_zero, add_zero] at hlim hlim'
    filter_upwards [he, hlim.eventually_lt hlim' hslt,
      (tendsto_floor I s).eventually (gt_mem_nhds hs)] with x hx hl h
    refine lt_of_le_of_lt (div_le_div_of_nonneg_right ?_ (pow_nonneg hx.1.le _)) h
    apply Nat.cast_le.mpr
    apply Nat.card_mono (finite_window I hx.2)
    refine Set.inter_subset_inter ?_ (Set.Subset.refl _)
    apply window_mono hx.1 hx.2
    change r + |(⌊x⌋₊ : ℝ) / x - 1| < (⌊x⌋₊ : ℝ) / x * s at hl
    rw [div_mul_eq_mul_div, div_sub_one hx.1.ne', abs_div, abs_of_pos hx.1,
      abs_sub_comm, add_div_eq_mul_add_div _ _ hx.1.ne', div_lt_div_iff_of_pos_right hx.1,
      mul_comm r] at hl
    exact hl.le

/-- Multiply the individual asymptotics and pass to a sum over tuples of ideals. -/
theorem weightedIdealCount : WeightedIdealCountStatement.{u,v,w} := by
  intro ι _ K _ _ r hr x hx α J c hc
  let C := ∏ i, (9 : ℝ) ^ finrank ℚ (K i)
  have hb : Summable (fun a => C * ‖c a * ∏ i, mass (J a i)‖) := hc.norm.mul_left C
  rw [← tsum_mul_left]
  refine tendsto_tsum_of_dominated_convergence hb (fun a => ?_) ?_
  · have hh := (tendsto_finsetProd Finset.univ fun i _ =>
      (tendsto_count (J a i) (hr i).1).comp (hx i)).const_mul (c a)
    rw [Finset.prod_mul_distrib, mul_left_comm] at hh
    exact hh
  · have he : ∀ᶠ n in atTop, ∀ i, 0 < x n i :=
      eventually_all.mpr (fun i => (hx i).eventually (eventually_gt_atTop 0))
    filter_upwards [he] with n hn a
    rw [norm_mul, norm_mul, mul_left_comm C, norm_prod, norm_prod]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    unfold C
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
    have hnonneg : 0 ≤ count (J a i) (r i) (x n i) := by
      unfold count
      exact div_nonneg (Nat.cast_nonneg _) (pow_nonneg (hn i).le _)
    rw [Real.norm_of_nonneg hnonneg,
      Real.norm_of_nonneg (show 0 ≤ mass (J a i) from (inv_pos.mpr (absNorm_pos _)).le)]
    exact count_le _ (hr i).2 (hn i)

end Langlands.Global.IdealCount
