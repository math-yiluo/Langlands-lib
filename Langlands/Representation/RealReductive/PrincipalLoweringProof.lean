import Langlands.Representation.RealReductive.PrincipalLoweringStatement

/-! # Injectivity of principal lowering in positive degree -/

noncomputable section

namespace Langlands.RealReductive.ParabolicPair

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]

private theorem lower_kernel_zero {D E F : 𝔸} (hE : adOp D E = E) (hEF : adOp E F = D)
    {t : ℝ} (ht : 0 < t) {Y : 𝔸} (hY : adOp D Y = t • Y) (hF : adOp F Y = 0) :
    Y = 0 := by
  by_contra hne
  have comm (x y z : 𝔸) :
      adOp x (adOp y z) - adOp y (adOp x z) = adOp (adOp x y) z := by
    rw [adOp_apply x y, adOp_commutator]
    rfl
  have raise (n : ℕ) : ∃ Z : 𝔸, Z ≠ 0 ∧ adOp D Z = (t + n) • Z ∧
      ∃ r : ℝ, 0 ≤ r ∧ adOp E (adOp F Z) = (-r) • Z := by
    induction n with
    | zero => exact ⟨Y, hne, by simpa using hY, 0, le_rfl, by simp [hF]⟩
    | succ n ih =>
      obtain ⟨Z, hZ, hw, r, hr, hrZ⟩ := ih
      have hp : 0 < r + (t + n) := by positivity
      have hl : adOp F (adOp E Z) = (-(r + (t + n))) • Z := by
        have h := comm E F Z
        rw [hEF, hw, hrZ] at h
        rw [neg_add, add_smul, neg_smul (t + (n : ℝ)), ← sub_eq_add_neg]
        rw [← h, sub_sub_cancel]
      refine ⟨adOp E Z, ?_, ?_, _, hp.le, by rw [hl, map_smul]⟩
      · intro h
        rw [h, map_zero] at hl
        exact (smul_ne_zero (neg_ne_zero.mpr hp.ne') hZ) hl.symm
      · have h := comm D E Z
        rw [hE, hw, map_smul] at h
        rw [Nat.cast_succ, ← add_assoc, add_smul, one_smul, add_comm]
        exact sub_eq_iff_eq_add.mp h
  obtain ⟨b, hb⟩ := (Module.End.finite_hasEigenvalue (adOp D)).bddAbove
  obtain ⟨n, hn⟩ := exists_nat_gt b
  obtain ⟨Z, hZ, hw, -⟩ := raise n
  have hle : t + n ≤ b :=
    hb (Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr hw, hZ⟩)
  linarith

variable [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  (P : ParabolicPair R)

private theorem simple_cross_zero {i j : P.simpleRestrictedRoots} (hne : i ≠ j)
    {X Y : 𝔸} (hX : X ∈ P.rootSpace i.val) (hY : Y ∈ P.rootSpace j.val) :
    adOp X (R.dagger Y) = 0 := by
  have hm := P.lie_mem_rootSpace hX (P.dagger_mem_rootSpace hY)
  rw [← sub_eq_add_neg] at hm
  by_contra h
  have hroot : P.IsRoot (i.val - j.val) :=
    ⟨sub_ne_zero.mpr (fun e => hne (Subtype.ext e)), fun hb => h (by
      rw [hb, Submodule.mem_bot] at hm
      exact hm)⟩
  rcases lt_or_gt_of_ne (P.isRoot_apply_regularElement_ne_zero hroot) with hn | hp
  · have hj : -(i.val - j.val) ∈ P.positiveRoots :=
      ⟨P.isRoot_neg hroot, by simpa only [LinearMap.neg_apply, neg_pos] using hn⟩
    exact j.property.2 i.val i.property.1 _ hj (by abel)
  · exact i.property.2 _ ⟨hroot, hp⟩ j.val j.property.1 (by abel)

private theorem exists_raising (hP : P.IsMinimal)
    (D : P.splitPart) (hc : D ∈ P.centralSplitOrthogonal)
    (hd : ∀ i : P.simpleRestrictedRoots, i.val D = 1)
    (X : P.simpleRestrictedRoots → 𝔸) (hx : ∀ i, X i ∈ P.rootSpace i.val)
    (hne : ∀ i, X i ≠ 0) :
    ∃ E, adOp (D : 𝔸) E = E ∧ adOp E (∑ i, R.dagger (X i)) = (D : 𝔸) := by
  classical
  let F := ∑ i, R.dagger (X i)
  -- The part of the split subspace obtained by lowering elements of degree one.
  let W : Submodule ℝ P.splitPart := {
    carrier := {H | ∃ E, adOp (D : 𝔸) E = E ∧ adOp E F = (H : 𝔸)}
    zero_mem' := ⟨0, map_zero _, by simp [adOp_apply]⟩
    add_mem' := by
      rintro A B ⟨E, he, ha⟩ ⟨E', he', hb⟩
      refine ⟨E + E', by rw [map_add, he, he'], ?_⟩
      rw [Submodule.coe_add, ← ha, ← hb]
      simp only [adOp_apply, add_mul, mul_add]
      abel
    smul_mem' := by
      rintro c A ⟨E, he, ha⟩
      exact ⟨c • E, by rw [map_smul, he], by
        rw [adOp_smul, LinearMap.smul_apply, ha, Submodule.coe_smul]⟩ }
  have horth : P.splitTraceForm.orthogonal W ≤ P.centralSplitRange := by
    intro H hH
    apply P.mem_centralSplitRange_iff_simpleRestrictedRoots.mpr
    intro i
    let A : P.splitPart := ⟨_, P.commutator_dagger_mem_splitPart hP (hx i)⟩
    have hA : A ∈ W := by
      refine ⟨X i, ?_, ?_⟩
      · rw [adOp_apply, (P.mem_rootSpace.mp (hx i)).2 D, hd, one_smul]
      · unfold F
        rw [map_sum, Finset.sum_eq_single i]
        · rfl
        · exact fun j _ hj => simple_cross_zero P (Ne.symm hj) (hx i) (hx j)
        · simp
    have hz : traceForm (X i * R.dagger (X i) - R.dagger (X i) * X i) H = 0 :=
      hH A hA
    rw [P.traceForm_commutator_dagger (hx i), traceForm_comm (X i)] at hz
    exact (mul_eq_zero.mp hz).resolve_right (traceForm_dagger_self_pos (R := R) (hne i)).ne'
  have hpos (H : P.splitPart) (h : P.splitTraceForm H H = 0) : H = 0 := by
    by_contra hn
    exact (P.traceForm_self_pos_of_mem H.property (fun e => hn (Subtype.ext e))).ne' h
  have hnd : P.splitTraceForm.Nondegenerate :=
    ⟨fun H h => hpos H (h H), fun H h => hpos H (h H)⟩
  have hD : D ∈ W := by
    rw [← LinearMap.BilinForm.orthogonal_orthogonal hnd P.splitTraceForm_isRefl W]
    exact fun H hH => hc H (horth hH)
  exact hD

/-- Lowering by the sum of the adjoints of nonzero simple root vectors
is injective on every positive weight space for the principal grading. -/
theorem principalLowering : PrincipalLowering.{u,v} := by
  intro 𝔸 _ _ _ _ _ G _ _ _ R P hP D hc hd X hx hne t ht Y hY hF
  obtain ⟨E, he, hEF⟩ := exists_raising P hP D hc hd X hx hne
  exact lower_kernel_zero he hEF ht hY hF

end Langlands.RealReductive.ParabolicPair
