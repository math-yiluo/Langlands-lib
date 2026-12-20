import Langlands.Endoscopy.Generic.PeriodDifference
import Langlands.Endoscopy.Generic.PacketPeriodProof
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Bounds and covariance after taking a left difference -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open Langlands.Archimedean Langlands.RealReductive MeasureTheory Filter
open scoped Manifold ContDiff Topology NNReal

universe g j i h m

section
variable {G : Type g} [Group G] [TopologicalSpace G]
    {U : Subgroup G} [MeasurableSpace U] [BorelSpace U] (χ : U →* ℂˣ) (μ : Measure U)
    (R : HilbertRepresentation.{g,j} G) (L : R.Space →L[ℂ] ℂ)

omit [BorelSpace U] [MeasurableSpace U] [TopologicalSpace G] in
private theorem inv_norm (hχ : ∀ x, ‖(χ x : ℂ)‖ = 1) (x : U) : ‖((χ x)⁻¹ : ℂˣ).val‖ = 1 := by
  rw [← map_inv, hχ]

private def cutLinear [μ.IsHaarMeasure] (hχ : Continuous χ)
    {c : U → ℂ} (hc : Continuous c ∧ HasCompactSupport c) : R.Space →L[ℂ] ℂ where
  toFun := cutoffPeriod U χ μ R L c
  map_add' v w := by
    unfold cutoffPeriod
    rw [← integral_add (integrable_cutoffPeriod_integrand χ μ R L hχ hc v)
      (integrable_cutoffPeriod_integrand χ μ R L hχ hc w)]
    simp only [map_add, mul_add]
  map_smul' z v := by
    unfold cutoffPeriod
    simp only [map_smul, RingHom.id_apply, smul_eq_mul]
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun _ => mul_left_comm _ _ _)
  cont := by
    apply continuousOn_univ.mp
    apply continuousOn_integral_of_compact_support (f := fun (v : R.Space) (x : U) =>
      c x * ((χ x)⁻¹ : ℂˣ).val * L (R.action x.val v)) hc.2
    · exact (((hc.1.comp continuous_snd).mul (Units.continuous_coe_inv.comp
        (hχ.comp continuous_snd))).mul (L.continuous.comp (R.continuous_action.comp
        ((continuous_subtype_val.comp continuous_snd).prodMk continuous_fst)))).continuousOn
    · intro v x _ hx
      have hz : c x = 0 := by
        by_contra hn
        exact hx (subset_closure (show x ∈ Function.support c from hn))
      simp [hz]

omit [BorelSpace U] [MeasurableSpace U] [TopologicalSpace G] in
private theorem cut_dominate (hχ : ∀ x, ‖(χ x : ℂ)‖ = 1) {c : U → ℂ} (hc : ∀ x, ‖c x‖ ≤ 1)
    (x : U) (z : ℂ) : ‖c x * ((χ x)⁻¹ : ℂˣ).val * z‖ ≤ ‖z‖ := by
  rw [norm_mul, norm_mul, inv_norm χ hχ, mul_one]
  exact mul_le_of_le_one_left (norm_nonneg z) (hc x)

private theorem cut_limit (hχ : Continuous χ) (hu : ∀ x, ‖(χ x : ℂ)‖ = 1)
    (c : ℕ → U → ℂ) (hc : ∀ n, Continuous (c n)) (hb : ∀ n x, ‖c n x‖ ≤ 1)
    (ht : ∀ x, Tendsto (fun n => c n x) atTop (𝓝 1)) (v : R.Space)
    (hi : Integrable (fun x : U => L (R.action x.val v)) μ) :
    Tendsto (fun n => cutoffPeriod U χ μ R L (c n) v) atTop
      (𝓝 (∫ x : U, ((χ x)⁻¹ : ℂˣ).val * L (R.action x.val v) ∂μ)) := by
  unfold cutoffPeriod
  refine tendsto_integral_of_dominated_convergence (fun x : U => ‖L (R.action x.val v)‖)
    (fun n => ?_) hi.norm (fun n => ae_of_all _ fun x => cut_dominate χ hu (hb n) x _) ?_
  · exact (((hc n).mul (Units.continuous_coe_inv.comp hχ)).aestronglyMeasurable.mul
      hi.aestronglyMeasurable)
  · filter_upwards with x
    simpa only [one_mul] using ((ht x).mul_const ((χ x)⁻¹ : ℂˣ).val).mul_const (L (R.action x.val v))

set_option maxHeartbeats 600000 in
private theorem cut_bound [μ.IsHaarMeasure] (hχ : Continuous χ) (hu : ∀ x, ‖(χ x : ℂ)‖ = 1)
    {𝔤 : Type h} [NormedAddCommGroup 𝔤] [NormedSpace ℝ 𝔤]
    {M : Type m} [TopologicalSpace M] (I : ModelWithCorners ℝ 𝔤 M)
    [ChartedSpace M G] [LieGroup I ∞ G]
    [BarrelledSpace ℂ (DerivativeSmoothVectors I R.action)]
    (c : ℕ → U → ℂ) (hc : ∀ n, Continuous (c n) ∧ HasCompactSupport (c n))
    (hb : ∀ n x, ‖c n x‖ ≤ 1)
    (hi : ∀ v : smoothVectors I R.action, Integrable (fun x : U => L (R.action x.val v.val)) μ) :
    ∃ (S : Finset (List 𝔤)) (C : ℝ), ∀ v : smoothVectors I R.action, ∀ n,
      ‖cutoffPeriod U χ μ R L (c n) v.val‖ ≤ C * ∑ Xs ∈ S, ‖iteratedLieDerivative I R.action Xs v‖ := by
  classical
  let e := DerivativeSmoothVectors.toSmooth I R.action
  let T := fun n => (cutLinear χ μ R L hχ (hc n)).comp
    (DerivativeSmoothVectors.derivativeCLM I R.action [])
  let p := fun n => (normSeminorm ℂ ℂ).comp (T n).toLinearMap
  have hp (n) (v : DerivativeSmoothVectors I R.action) : p n v =
      ‖cutoffPeriod U χ μ R L (c n) (e v).val‖ := by
    change ‖cutoffPeriod U χ μ R L (c n) (DerivativeSmoothVectors.derivativeCLM I R.action [] v)‖ = _
    simp [e]
  have hbdd : BddAbove (Set.range p) := by
    apply Seminorm.bddAbove_range_iff.mpr
    intro v
    refine ⟨∫ x : U, ‖L (R.action x.val (e v).val)‖ ∂μ, Set.forall_mem_range.mpr fun n => ?_⟩
    rw [hp]
    exact norm_integral_le_of_norm_le (hi (e v)).norm (ae_of_all _ fun x => cut_dominate χ hu (hb n) x _)
  have hcont := Seminorm.continuous_iSup p (fun n => continuous_norm.comp (T n).continuous) hbdd
  rw [← Seminorm.coe_iSup_eq hbdd] at hcont
  obtain ⟨S, C, -, hC⟩ := Seminorm.bound_of_continuous
    (DerivativeSmoothVectors.withSeminorms_wordSeminormFamily I R.action) (⨆ i, p i) hcont
  refine ⟨S, C, fun v n => ?_⟩
  have h₁ : ‖cutoffPeriod U χ μ R L (c n) v.val‖ ≤
      (C : ℝ) * (S.sup (DerivativeSmoothVectors.wordSeminormFamily I R.action)) (e.symm v) := by
    have h := Seminorm.le_def.mp hC (e.symm v)
    rw [Seminorm.iSup_apply hbdd, smul_apply, NNReal.smul_def, smul_eq_mul] at h
    have hv := (le_ciSup (Seminorm.bddAbove_range_iff.mp hbdd (e.symm v)) n).trans h
    simpa only [hp, LinearEquiv.apply_symm_apply] using hv
  refine h₁.trans (mul_le_mul_of_nonneg_left ?_ C.coe_nonneg)
  refine Seminorm.finset_sup_apply_le
    (Finset.sum_nonneg fun Xs _ => norm_nonneg _) fun Xs hXs => ?_
  rw [DerivativeSmoothVectors.wordSeminormFamily_apply, LinearEquiv.apply_symm_apply]
  exact Finset.single_le_sum (f := fun Xs => ‖iteratedLieDerivative I R.action Xs v‖)
    (fun Xs _ => norm_nonneg _) hXs

private def difference (u : U) (b : ℂ) : R.Space →L[ℂ] ℂ :=
  (L.comp (R.action u.val)) - b • L

omit [MeasurableSpace U] [BorelSpace U] in
private theorem difference_apply (u : U) (b : ℂ) (x : U) (v : R.Space) :
    difference R L u b (R.action x.val v) =
    L (R.action (u * x).val v) - b * L (R.action x.val v) := by
  simp [difference, mul_apply_eq_comp]

variable [IsTopologicalGroup G] [μ.IsHaarMeasure]

private theorem cut_left (hχ : Continuous χ)
    {c : U → ℂ} (hc : Continuous c ∧ HasCompactSupport c) (u : U) (b : ℂ) (v : R.Space) :
    cutoffPeriod U χ μ R (difference R L u b) c v =
    (χ u : ℂ) * cutoffPeriod U χ μ R L (fun x => c (u⁻¹ * x)) v - b * cutoffPeriod U χ μ R L c v := by
  have hl : cutoffPeriod U χ μ R (L.comp (R.action u.val)) c v =
      (χ u : ℂ) * cutoffPeriod U χ μ R L (fun x => c (u⁻¹ * x)) v := by
    unfold cutoffPeriod
    rw [← integral_const_mul, ← integral_mul_left_eq_self (μ := μ)
      (fun x => (χ u : ℂ) * (c (u⁻¹ * x) * ((χ x)⁻¹ : ℂˣ).val * L (R.action x.val v))) u]
    apply integral_congr_ae
    filter_upwards with x
    simp only [inv_mul_cancel_left, map_mul, mul_inv_rev, Units.val_mul, Subgroup.coe_mul,
      mul_apply_eq_comp, ContinuousLinearMap.comp_apply]
    rw [← mul_assoc, ← mul_assoc, mul_comm _ ((χ u)⁻¹).val, ← mul_assoc, mul_right_comm (χ u).val (c x), Units.mul_inv, one_mul]
  rw [← hl]
  unfold cutoffPeriod
  rw [← integral_const_mul, ← integral_sub
    (integrable_cutoffPeriod_integrand χ μ R (L.comp (R.action u.val)) hχ hc v)
    ((integrable_cutoffPeriod_integrand χ μ R L hχ hc v).const_mul b)]
  apply integral_congr_ae
  filter_upwards with x
  simp only [difference, sub_apply, smul_apply,
    smul_eq_mul, mul_sub, mul_left_comm b]

private theorem cut_error (hχ : Continuous χ) (hu : ∀ x, ‖(χ x : ℂ)‖ = 1)
    {c : U → ℂ} (hc : Continuous c ∧ HasCompactSupport c) (u : U) (v : R.Space) :
    ‖cutoffPeriod U χ μ R L (fun x => c (u⁻¹ * x)) v - cutoffPeriod U χ μ R L c v‖ ≤
    ∫ x, ‖c (u⁻¹ * x) - c x‖ * ‖L (R.action x.val v)‖ ∂μ := by
  have hcu : Continuous (fun x => c (u⁻¹ * x)) ∧ HasCompactSupport (fun x => c (u⁻¹ * x)) :=
    ⟨hc.1.comp (continuous_const.mul continuous_id), hc.2.comp_homeomorph (Homeomorph.mulLeft u⁻¹)⟩
  unfold cutoffPeriod
  rw [← integral_sub (integrable_cutoffPeriod_integrand χ μ R L hχ hcu v)
    (integrable_cutoffPeriod_integrand χ μ R L hχ hc v)]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  apply integral_congr_ae
  filter_upwards with x
  rw [← sub_mul, ← sub_mul, norm_mul, norm_mul, inv_norm χ hu, mul_one]

end

set_option maxHeartbeats 800000 in
/-- Generic existence from integrable left differences and a nondecaying
sum of the original cutoff periods. -/
theorem periodDifference : PeriodDifferenceStatement.{g,j,i,h,m} := by
  intro F _ _ _ 𝔤 _ _ M _ I G _ _ _ _ w _ _ μ _ _ J _ R _ L c u b f hne hc hb ht hi hn
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  let D := fun a => difference (R a) (L a) u b
  have hD (a) (v : smoothVectors I (R a).action) :
      Integrable (fun x : w.U => D a ((R a).action x.val v.val)) μ := by
    simp only [D, difference_apply]
    exact hi a v
  apply packetPeriod I w μ R D c hc
  · intro a
    obtain ⟨S, C, h⟩ := cut_bound w.χ μ (R a) (D a) w.continuous w.unitary I c hc hb (hD a)
    exact ⟨S, C, fun v => Eventually.of_forall (h v)⟩
  · intro a t v
    have h := cut_limit w.χ μ (R a) (D a) w.continuous w.unitary c (fun n => (hc n).1)
      hb ht v.val (hD a v)
    have h' := cut_limit w.χ μ (R a) (D a) w.continuous w.unitary (fun n x => c n (x * t⁻¹))
      (fun n => (hc n).1.comp (continuous_id.mul continuous_const)) (fun n x => hb n _)
      (fun x => ht _) v.val (hD a v)
    simpa only [sub_self] using h'.sub h
  · obtain ⟨v, he, hv⟩ := hn
    refine ⟨v, fun hz => hv ?_⟩
    let A := fun a n => cutoffPeriod w.U w.χ μ (R a) (L a) (c n) (v a).val
    let B := fun a n => cutoffPeriod w.U w.χ μ (R a) (L a) (fun x => c n (u⁻¹ * x)) (v a).val
    have hE (a) : Tendsto (fun n => B a n - A a n) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      exact squeeze_zero (fun _ => norm_nonneg _)
        (fun n => cut_error w.χ μ (R a) (L a) w.continuous w.unitary (hc n) u (v a).val) (he a)
    have hsum : Tendsto (fun n => ∑ a, (B a n - A a n)) atTop (𝓝 0) := by
      simpa using tendsto_finsetSum (a := fun _ : J => (0 : ℂ)) Finset.univ (fun a _ => hE a)
    have h := (hz.sub (hsum.const_mul (w.χ u : ℂ))).const_mul ((w.χ u : ℂ) - b)⁻¹
    simp only [mul_zero, sub_zero] at h
    apply h.congr'
    filter_upwards with n
    change ((w.χ u : ℂ) - b)⁻¹ * ((∑ a, cutoffPeriod w.U w.χ μ (R a) (D a) (c n) (v a).val) -
      (w.χ u : ℂ) * ∑ a, (B a n - A a n)) = ∑ a, A a n
    apply (inv_mul_eq_iff_eq_mul₀ (sub_ne_zero.mpr hne)).mpr
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro a _
    rw [show D a = difference (R a) (L a) u b from rfl, cut_left w.χ μ (R a) (L a) w.continuous (hc n) u b]
    change (w.χ u : ℂ) * B a n - b * A a n - (w.χ u : ℂ) * (B a n - A a n) = _
    ring

end Langlands.Endoscopy.Generic
