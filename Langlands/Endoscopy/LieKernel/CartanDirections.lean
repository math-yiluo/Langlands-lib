import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.Group.Pointwise

/-! # Replacing Cartan parameters in a diagonal action -/

noncomputable section
namespace Langlands.Endoscopy.LieKernel.CartanTruncation
open Filter Topology Metric
open scoped Pointwise

variable {F : Type*} [NontriviallyNormedField F]

/-- The weight cutoff for an expanding target is linear in the level. -/
private theorem small_coordinate {π a : F} (hp : 0 < ‖π‖) (hp' : ‖π‖ < 1)
    (ha : a ≠ 0) {M δ : ℝ} (hM : 0 < M) (hd : 0 < δ) :
    ∃ b : ℕ, ∀ (n : ℕ) (k : ℤ), ↑(b * (n + 1)) < k → ∀ v : F,
      ‖a ^ n * (π ^ (-k) * v)‖ ≤ M → ‖v‖ ≤ δ := by
  obtain ⟨b, hb⟩ := exists_pow_lt_of_lt_one (lt_min (norm_pos_iff.mpr ha) (div_pos hd hM)) hp'
  obtain ⟨hba, hbd⟩ := lt_min_iff.mp hb
  refine ⟨b, fun n k hk v hv => ?_⟩
  rw [norm_mul, norm_pow, norm_mul, norm_zpow, zpow_neg, ← div_eq_inv_mul,
    ← mul_div_assoc, div_le_iff₀ (zpow_pos hp _)] at hv
  apply le_of_mul_le_mul_left _ (pow_pos (norm_pos_iff.mpr ha) n)
  have h1 : ‖π‖ ^ k ≤ (‖π‖ ^ b) ^ n * ‖π‖ ^ b := by
    rw [← pow_succ, ← pow_mul, ← zpow_natCast]
    exact zpow_right_anti₀ hp hp'.le hk.le
  calc ‖a‖ ^ n * ‖v‖ ≤ M * ‖π‖ ^ k := hv
    _ ≤ M * (‖a‖ ^ n * ‖π‖ ^ b) := by
      apply mul_le_mul_of_nonneg_left (h1.trans _) hM.le
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (pow_pos hp b).le hba.le n)
        (pow_pos hp b).le
    _ = ‖a‖ ^ n * (‖π‖ ^ b * M) := by ring
    _ ≤ ‖a‖ ^ n * δ := mul_le_mul_of_nonneg_left ((lt_div_iff₀ hM).mp hbd).le (by positivity)

variable {Γ E L ι : Type*} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  [AddCommGroup E] [Module F E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [DistribMulAction Γ E] [ContinuousSMul Γ E] [AddCommGroup L] [Fintype ι]

/-- A parameter `z` which is nonpositive on the small weights sends a slight
perturbation of the source back to a fixed compact set under its inverse. -/
theorem replacement [ProperSpace F] (T : Subgroup Γ)
    (A : L → Γ) (w : ι → L →+ ℤ) (π : F) (hp : 0 < ‖π‖) (hp' : ‖π‖ < 1)
    (e : E ≃L[F] (ι → F))
    (he : ∀ y v i, e ((A y)⁻¹ • v) i = π ^ (-w i y) * e v i)
    (hc : ∀ (g : Γ) (c : F) (v : E), g • (c • v) = c • (g • v))
    (R : Set Γ) (hR : IsCompact R) (hcov : ∀ g : Γ, ∃ u ∈ R, ∃ v ∈ R, ∃ y, g = u * A y * v)
    (U V : Set E) (hU : IsCompact U) (hUV : U ⊆ V) (hV : IsOpen V)
    (hprop : ∀ B : Set E, IsCompact B → ∃ C : Set Γ, IsCompact C ∧
      ∀ x ∈ V, ∀ g : Γ, g⁻¹ • x ∈ B → ∃ p ∈ C, ∃ q ∈ C, ∃ t : T, g = p * t.val * q)
    (a : F) (ha : a ≠ 0) (B : Set E) (hB : IsCompact B) :
    ∃ (b : ℕ) (W : Set Γ), IsCompact W ∧ ∀ n : ℕ, ∀ g : Γ,
      (∃ x ∈ U, a ^ n • (g⁻¹ • x) ∈ B) → ∃ u ∈ R, ∃ v ∈ R, ∃ y, g = u * A y * v ∧
        ∀ z, (∀ i, w i y ≤ ↑(b * (n + 1)) → w i z ≤ 0) →
          ∃ p ∈ W, ∃ q ∈ W, ∃ t : T, A z = p * t.val * q := by
  classical
  have herr : ∀ᶠ d in 𝓝 (0 : ι → F), ∀ p ∈ R ×ˢ U, p.2 + p.1 • e.symm d ∈ V := by
    refine (hR.prod hU).eventually_forall_of_forall_eventually fun p h => ?_
    have ht : Continuous fun z : (ι → F) × Γ × E => z.2.2 + z.2.1 • e.symm z.1 :=
      continuous_snd.snd.add (continuous_snd.fst.smul (e.symm.continuous.comp continuous_fst))
    exact ht.continuousAt.eventually (hV.eventually_mem (by simpa using hUV h.2))
  obtain ⟨δ, hd, hδ⟩ := Metric.mem_nhds_iff.mp herr
  have hcompact := ((hR.inv.smul_set hU).union (hR.smul_set hB)).image e.continuous
  obtain ⟨M, hM, hbound⟩ := hcompact.isBounded.exists_pos_norm_le
  obtain ⟨b, hb⟩ := small_coordinate hp hp' ha hM (half_pos hd)
  obtain ⟨C, hC, hC'⟩ := hprop (e.symm '' closedBall 0 M)
    ((isCompact_closedBall _ _).image e.symm.continuous)
  refine ⟨b, R⁻¹ * C ∪ C, (hR.inv.mul hC).union hC, ?_⟩
  rintro n g ⟨x, hx, hx'⟩
  obtain ⟨u, hu, v, hv, y, rfl⟩ := hcov g
  refine ⟨u, hu, v, hv, y, rfl, fun z hz => ?_⟩
  let r := e (u⁻¹ • x)
  have hr : ‖r‖ ≤ M := hbound _ ⟨_, Or.inl ⟨_, Set.inv_mem_inv.mpr hu, _, hx, rfl⟩, rfl⟩
  have hs : ‖e (v • (a ^ n • ((u * A y * v)⁻¹ • x)))‖ ≤ M :=
    hbound _ ⟨_, Or.inr ⟨v, hv, _, hx', rfl⟩, rfl⟩
  rw [hc, ← mul_smul, mul_inv_rev, mul_inv_rev, mul_inv_cancel_left, mul_smul, map_smul] at hs
  let r' : ι → F := fun i => if w i y ≤ ↑(b * (n + 1)) then r i else 0
  have hsmall : ‖r' - r‖ ≤ δ / 2 := by
    refine (pi_norm_le_iff_of_nonneg (half_pos hd).le).2 fun i => ?_
    simp only [Pi.sub_apply, r']
    split
    · simpa using (half_pos hd).le
    · rename_i hi
      rw [zero_sub, norm_neg]
      apply hb n _ (lt_of_not_ge hi)
      have h := (norm_le_pi_norm _ i).trans hs
      rw [Pi.smul_apply, smul_eq_mul, he] at h
      exact h
  have hnear := hδ (show r' - r ∈ ball 0 δ by
    rw [mem_ball, dist_zero_right]; exact hsmall.trans_lt (half_lt_self hd)) (u,x) ⟨hu,hx⟩
  change x + u • e.symm (r' - r) ∈ V at hnear
  rw [map_sub, smul_sub, show e.symm r = u⁻¹ • x from e.symm_apply_apply _, smul_inv_smul,
    add_sub_cancel] at hnear
  have hm : (u * A z)⁻¹ • (u • e.symm r') ∈ e.symm '' closedBall 0 M := by
    rw [mul_inv_rev, mul_smul, inv_smul_smul]
    refine ⟨e _, ?_, e.symm_apply_apply _⟩
    rw [mem_closedBall, dist_zero_right]
    refine (pi_norm_le_iff_of_nonneg hM.le).2 fun i => ?_
    rw [he, e.apply_symm_apply]
    simp only [r']
    split
    · rename_i hi
      have hz' := zpow_right_anti₀ hp hp'.le (neg_nonneg.mpr (hz i hi))
      simp only [zpow_zero] at hz'
      rw [norm_mul, norm_zpow]
      exact (mul_le_of_le_one_left (norm_nonneg _) hz').trans ((norm_le_pi_norm _ i).trans hr)
    · simpa using hM.le
  obtain ⟨p, hpC, q, hqC, t, ht⟩ := hC' _ hnear _ hm
  exact ⟨u⁻¹ * p, Or.inl ⟨_, Set.inv_mem_inv.mpr hu, p, hpC, rfl⟩, q, Or.inr hqC, t,
    by rw [mul_assoc u⁻¹ p, mul_assoc u⁻¹, ← ht, inv_mul_cancel_left]⟩

end Langlands.Endoscopy.LieKernel.CartanTruncation
