import Langlands.Endoscopy.LieKernel.CartanWeightCut
import Langlands.Endoscopy.LieKernel.CartanDirections
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Linear control of a shift of the Cartan parameter -/

noncomputable section
namespace Langlands.Endoscopy.LieKernel.CartanTruncation
open Metric
open scoped Pointwise

variable {L ι : Type*} [AddCommGroup L] [Fintype ι]

/-- One element of bounded cost decreases all positive coordinates at once. -/
theorem shift_one (w : ι → L →+ ℤ) (cost : L → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : L, ∃ z : L, cost z ≤ C ∧
      ∀ i, w i (x - z) ≤ max 0 (w i x - 1) := by
  classical
  let key (x : L) (i : ι) := (1 - w i x).toNat
  let T := Set.range key
  let A := {a | Minimal (· ∈ T) a}
  have hA : A.Finite := by
    apply WellQuasiOrderedLE.finite_of_isAntichain
    intro a ha b hb hne hab
    exact hne (le_antisymm hab (hb.2 ha.1 hab))
  have rep (a : A) : ∃ z, key z = a.val := a.property.1
  choose f hf using rep
  have := hA.fintype
  obtain ⟨C, hC⟩ := (Set.finite_range (cost ∘ f)).bddAbove
  refine ⟨max 0 C, le_max_left _ _, fun x => ?_⟩
  obtain ⟨b, hb, hb'⟩ := (Set.isPWO_of_wellQuasiOrderedLE T).exists_le_minimal
    (show key x ∈ T from ⟨x, rfl⟩)
  let a : A := ⟨b, hb'⟩
  refine ⟨f a, le_trans (hC (Set.mem_range_self a)) (le_max_right _ _), fun i => ?_⟩
  have hi : key (f a) i ≤ key x i := (congrFun (hf a) i).trans_le (hb i)
  dsimp [key] at hi
  rw [map_sub]
  omega

/-- Iterate simultaneous shifts with a subadditive cost. -/
theorem shift_many (w : ι → L →+ ℤ) (cost : L → ℝ) (h0 : cost 0 = 0)
    (hadd : ∀ x y, cost (x + y) ≤ cost x + cost y) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (x : L), ∃ z : L, cost z ≤ C * N ∧
      ∀ i, w i (x - z) ≤ max 0 (w i x - N) := by
  obtain ⟨C, hC, hstep⟩ := shift_one w cost
  refine ⟨C, hC, ?_⟩
  intro N
  induction N with
  | zero => exact fun x => ⟨0, by simp [h0], fun i => by simp⟩
  | succ N ih =>
    intro x
    obtain ⟨z, hz, hw⟩ := ih x
    obtain ⟨d, hd, hdw⟩ := hstep (x - z)
    refine ⟨z + d, (hadd _ _).trans ((add_le_add hz hd).trans_eq (by push_cast; ring)), fun i => ?_⟩
    rw [← sub_sub]
    specialize hw i
    specialize hdw i
    omega

variable {F : Type*} [NontriviallyNormedField F]

/-- Bound a shifted coordinate by either the source or the scaled target bound. -/
theorem shifted_coordinate {π a r : F} {k k' : ℤ} {N : ℕ} {M : ℝ}
    (hp : 0 < ‖π‖) (hp' : ‖π‖ < 1) (hk : k' ≤ max 0 (k - N))
    (ha : ‖π‖ ^ N ≤ ‖a‖) (hr : ‖r‖ ≤ M) (hs : ‖a * (π ^ (-k) * r)‖ ≤ M) :
    ‖π ^ (-k') * r‖ ≤ M := by
  rw [norm_mul, norm_zpow]
  rcases le_max_iff.mp hk with hk | hk
  · have h := zpow_right_anti₀ hp hp'.le (neg_nonneg.mpr hk)
    simp only [zpow_zero] at h
    exact (mul_le_of_le_one_left (norm_nonneg _) h).trans hr
  · rw [norm_mul, norm_mul, norm_zpow, ← mul_assoc] at hs
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg r)) hs
    have h : (N : ℤ) + -k ≤ -k' := by omega
    refine (zpow_right_anti₀ hp hp'.le h).trans ?_
    simp only [zpow_add₀ hp.ne', zpow_natCast]
    exact mul_le_mul_of_nonneg_right ha (zpow_pos hp _).le

variable {Γ E : Type*} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  [AddCommGroup E] [Module F E] [TopologicalSpace E]
  [MulAction Γ E] [ContinuousSMul Γ E]

/-- A shift of linear cost moves the original point back to a fixed compact set. -/
theorem compact_return [ProperSpace F]
    (A : L → Γ) (h0 : A 0 = 1) (ha : ∀ x y, A (x + y) = A x * A y)
    (w : ι → L →+ ℤ) (π : F) (hp : 0 < ‖π‖) (hp' : ‖π‖ < 1)
    (e : E ≃L[F] (ι → F))
    (he : ∀ y v i, e ((A y)⁻¹ • v) i = π ^ (-w i y) * e v i)
    (hc : ∀ (g : Γ) (c : F) (v : E), g • (c • v) = c • (g • v))
    (K : Set Γ) (hK : IsCompact K) (hcov : ∀ g : Γ, ∃ u ∈ K, ∃ v ∈ K, ∃ y, g = u * A y * v)
    (H : Γ → ℝ) (hH : Continuous H) (h1 : H 1 = 0) (hm : ∀ g h, H (g * h) ≤ H g + H h)
    (U B : Set E) (hU : IsCompact U) (hB : IsCompact B) :
    ∃ (D : Set E) (C : ℝ), IsCompact D ∧ 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R →
      ∀ x ∈ U, ∀ (g : Γ) (a : F), a • (g⁻¹ • x) ∈ B → a ≠ 0 → -Real.log ‖a‖ ≤ R →
      ∃ p : Γ, p⁻¹ • x ∈ D ∧ H (p⁻¹ * g) ≤ C * R := by
  have hcompact := ((hK.inv.smul_set hU).union (hK.smul_set hB)).image e.continuous
  obtain ⟨M, hM, hbound⟩ := hcompact.isBounded.exists_pos_norm_le
  obtain ⟨P, hP⟩ := (hK.image hH).bddAbove
  obtain ⟨C, hC, hshift⟩ := shift_many w (fun y => H (A y)) (by rw [h0, h1])
    (by intro x y; rw [ha]; exact hm _ _)
  let d := -Real.log ‖π‖
  have hd : 0 < d := neg_pos.mpr (Real.log_neg hp hp')
  refine ⟨e.symm '' closedBall 0 M, C * (d⁻¹ + 1) + max 0 P,
    (isCompact_closedBall _ _).image e.symm.continuous, by positivity, ?_⟩
  intro R hR x hx g a hB' hne hlog
  let N := ⌈R / d⌉₊
  have hR0 : 0 ≤ R := by linarith
  have hN : (N : ℝ) ≤ (d⁻¹ + 1) * R := by
    apply (Nat.ceil_lt_add_one (div_nonneg hR0 hd.le)).le.trans
    rw [div_eq_mul_inv, add_mul, one_mul, mul_comm R]
    exact add_le_add le_rfl hR
  have hscale : ‖π‖ ^ N ≤ ‖a‖ := by
    rw [← Real.log_le_log_iff (pow_pos hp _) (norm_pos_iff.mpr hne), Real.log_pow]
    have h := (div_le_iff₀ hd).mp (show R / d ≤ (N : ℝ) from Nat.le_ceil _)
    dsimp [d] at h
    linarith
  obtain ⟨u, hu, v, hv, y, rfl⟩ := hcov g
  obtain ⟨z, hz, hw⟩ := hshift N y
  refine ⟨u * A (y - z), ?_, ?_⟩
  · have hr : ‖e (u⁻¹ • x)‖ ≤ M :=
      hbound _ ⟨_, Or.inl ⟨_, Set.inv_mem_inv.mpr hu, _, hx, rfl⟩, rfl⟩
    have hs : ‖e (v • (a • ((u * A y * v)⁻¹ • x)))‖ ≤ M :=
      hbound _ ⟨_, Or.inr ⟨v, hv, _, hB', rfl⟩, rfl⟩
    rw [hc, ← mul_smul, mul_inv_rev, mul_inv_rev, mul_inv_cancel_left, mul_smul, map_smul] at hs
    rw [mul_inv_rev, mul_smul]
    refine ⟨e _, ?_, e.symm_apply_apply _⟩
    rw [mem_closedBall, dist_zero_right]
    refine (pi_norm_le_iff_of_nonneg hM.le).2 fun i => ?_
    rw [he]
    have hi := (norm_le_pi_norm _ i).trans hs
    rw [Pi.smul_apply, smul_eq_mul, he] at hi
    exact shifted_coordinate hp hp' (hw i) hscale ((norm_le_pi_norm _ i).trans hr) hi
  · have hey : A y = A (y - z) * A z := by rw [← ha, sub_add_cancel]
    rw [hey, ← mul_assoc u (A (y - z)) (A z), mul_assoc _ (A z) v, inv_mul_cancel_left]
    refine (hm _ _).trans ?_
    rw [add_mul, mul_assoc]
    refine add_le_add (hz.trans (mul_le_mul_of_nonneg_left hN hC)) ?_
    have hv' : H v ≤ P := hP (Set.mem_image_of_mem _ hv)
    exact hv'.trans ((le_max_right _ _).trans (le_mul_of_one_le_right (le_max_left _ _) hR))

end Langlands.Endoscopy.LieKernel.CartanTruncation
