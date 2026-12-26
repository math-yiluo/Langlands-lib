import Langlands.Stabilization.Local.WeightedReal.GermLevi
import Langlands.Stabilization.Local.WeightedReal.ProjectedCorrectionProof
import Langlands.Stabilization.Local.WeightedReal.GermRestrictionProof
import Langlands.LinearAlgebra.GMFamilyFaceRestriction

/-! # Compatibility of logarithmic inversion with a Levi subsystem -/

noncomputable section

open Classical Langlands.GMFamily Module
open scoped TensorProduct RealInnerProductSpace

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal.LogGerms

universe u v

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {R T : Finset E} {a K : Submodule ℝ E}

private lemma subsystem (hR : IsRootSet R) (hK : IsLeviSpace R K) :
    ∃ x ∈ K, rootsAt R K = leviRoots R (posSet R x) ∧ centralSpace (rootsAt R K) = K := by
  obtain ⟨x, hx⟩ := hK
  have hmem : x ∈ K := hx ▸ (isRegular_leviSpaceOf (R := R) x).1
  have he : rootsAt R K = R.filter (fun α => ⟪α, x⟫ = 0) := by
    apply Finset.filter_congr
    intro α hα
    exact ⟨fun h => (restrictedRoot_eq_zero_iff_forall_inner K α).mp h x hmem,
      restrictedRoot_eq_zero_of_pairing_eq_zero hx hα⟩
  refine ⟨x, hmem, he.trans (leviRoots_posSet_eq_filter hR x).symm, ?_⟩
  rw [he, hx]
  ext y
  simp only [mem_centralSpace_iff, Finset.mem_filter, and_imp, mem_leviSpaceOf_iff]

private lemma larger_flat (ht : T ⊆ R) {L : Submodule ℝ E} (hl : IsLeviSpace T L) :
    IsLeviSpace R L := by
  obtain ⟨p, hp⟩ := exists_isRegular R L
  have he := hl.eq_leviSpaceOf_of_regular
    (show IsRegular T L p from ⟨hp.1, fun α hα => hp.2 α (ht hα)⟩)
  refine ⟨p, le_antisymm ?_ ?_⟩
  · intro y hy
    refine mem_leviSpaceOf_iff.mpr fun α hα hz => ?_
    have hzero : restrictedRoot L α = 0 := by_contra fun hn => hp.2 α hα hn hz
    exact (restrictedRoot_eq_zero_iff_forall_inner L α).mp hzero y hy
  · intro y hy
    rw [he]
    exact mem_leviSpaceOf_iff.mpr fun α hα hz => mem_leviSpaceOf_iff.mp hy α (ht hα) hz

private lemma levi_interval (hR : IsRootSet R) (ha : IsLeviSpace R a)
    (hK : K ∈ leviSpaces R a) :
    IsRootSet (rootsAt R K) ∧ IsLeviSpace (rootsAt R K) a ∧ centralSpace (rootsAt R K) = K ∧
    leviSpaces (rootsAt R K) a = (leviSpaces R a).filter (K ≤ ·) := by
  obtain ⟨hKa, hflat⟩ := (mem_leviSpaces_iff hR ha K).mp hK
  obtain ⟨x, hx, he, hc⟩ := subsystem hR hflat
  have ht : IsRootSet (rootsAt R K) := he.symm ▸ isRootSet_leviRoots_posSet hR x
  have hs : IsLeviSpace (rootsAt R K) a := by
    rw [he]
    exact isLeviSpace_leviRoots ha ⟨x, hKa hx⟩
  refine ⟨ht, hs, hc, ?_⟩
  ext L
  rw [Finset.mem_filter, mem_leviSpaces_iff ht hs, mem_leviSpaces_iff hR ha]
  constructor
  · rintro ⟨hL, hl⟩
    refine ⟨⟨hL, larger_flat (Finset.filter_subset _ _) hl⟩, ?_⟩
    rw [← hc]
    exact centralSpace_le_of_isLeviSpace hl
  · rintro ⟨⟨hL, hl⟩, hkl⟩
    rw [he]
    exact ⟨hL, isLeviSpace_leviRoots hl ⟨x, hkl hx⟩⟩

variable {q : ∀ L : Submodule ℝ E, L → ℝ} {t : ∀ L : Submodule ℝ E, L → {s : ℝ // s ≠ 0}}
  {r : Submodule ℝ E → Submodule ℝ E → logFunctions R a}
  {s : Submodule ℝ E → Submodule ℝ E → logFunctions T a}

private lemma table_exists (hR : IsRootSet R) (ha : IsLeviSpace R a) :
    ∃ r, IsProjectedTable R a q t r := by
  have hm (L J : Submodule ℝ E) (h : L ∈ leviSpaces R a ∧ J ∈ leviSpaces R a ∧ J ≤ L) :
      projectedRootSum R a L J (q L) (t L) ∈ logFunctions R a :=
    ((projectedCorrection_spec R a hR ha L h.1 (q L) (t L)).2.2 J h.2.1 h.2.2).1
  refine ⟨fun L J => if h : L ∈ leviSpaces R a ∧ J ∈ leviSpaces R a ∧ J ≤ L then
    ⟨_, hm L J h⟩ else 0, ?_⟩
  intro L hL J hJ h
  simp only [dite_eq_left (show L ∈ leviSpaces R a ∧ J ∈ leviSpaces R a ∧ J ≤ L from ⟨hL,hJ,h⟩)]

private lemma nested_roots {J : Submodule ℝ E} (hKJ : K ≤ J) :
    rootsAt (rootsAt R K) J = rootsAt R J := by
  ext α
  simp only [rootsAt, Finset.mem_filter]
  refine ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1, ?_⟩,h.2⟩⟩
  exact (restrictedRoot_eq_zero_iff_forall_inner K α).mpr fun y hy =>
    (restrictedRoot_eq_zero_iff_forall_inner J α).mp h.2 y (hKJ hy)

private lemma same_sum {J : Submodule ℝ E} (hKJ : K ≤ J) (L : Submodule ℝ E)
    (H : regular R a) (X : regular (rootsAt R K) a) (hx : X.val = H.val) :
    projectedRootSum (rootsAt R K) a L J (q L) (t L) X =
      projectedRootSum R a L J (q L) (t L) H := by
  simp only [projectedRootSum, nested_roots hKJ, realRootBase, hx]

private lemma row_formula (r : Submodule ℝ E → Submodule ℝ E → logFunctions R a)
    (H : regular R a) (J : Submodule ℝ E) (hne : J ≠ a) :
    (inverseRow R a r J).val H =
      -∑ L ∈ leviSpaces R a, if J < L then (inverseRow R a r L).val H * (r L J).val H else 0 := by
  let ev : logFunctions R a →ₗ[ℂ] ℂ :=
    (LinearMap.proj H).comp (logFunctions R a).toSubmodule.subtype
  change ev (inverseRow R a r J) = _
  rw [inverseRow, ite_eq_right hne, map_neg, map_sum]
  apply congrArg Neg.neg
  apply Finset.sum_congr rfl
  intro L _
  by_cases h : J < L
  · rw [dite_eq_left h, ite_eq_left h]
    rfl
  · rw [dite_eq_right h, ite_eq_right h, map_zero]

private lemma same_row (hI : leviSpaces T a = (leviSpaces R a).filter (K ≤ ·))
    (X : regular T a) (H : regular R a)
    (hs : ∀ L ∈ leviSpaces T a, ∀ J ∈ leviSpaces T a, J ≤ L → (s L J).val X = (r L J).val H)
    (J : Submodule ℝ E) (hJ : J ∈ leviSpaces T a) :
    (inverseRow T a s J).val X = (inverseRow R a r J).val H := by
  by_cases he : J = a
  · subst J
    rw [inverseRow, ite_eq_left rfl, inverseRow, ite_eq_left rfl]
    rfl
  have hkj := (Finset.mem_filter.mp (hI ▸ hJ : J ∈ (leviSpaces R a).filter (K ≤ ·))).2
  rw [row_formula s X J he, row_formula r H J he, hI, Finset.sum_filter]
  apply congrArg Neg.neg
  refine Finset.sum_congr rfl fun L hL => ?_
  by_cases h : J < L
  · have hkl := hkj.trans h.le
    have hl : L ∈ leviSpaces T a := by rw [hI]; exact Finset.mem_filter.mpr ⟨hL, hkl⟩
    rw [ite_eq_left hkl, ite_eq_left h, ite_eq_left h, hs L hl J hJ h.le, same_row hI X H hs L hl]
  · simp only [ite_eq_right h, ite_self]
termination_by finrank ℝ E - finrank ℝ J
decreasing_by
  have hdim := Submodule.finrank_lt_finrank_of_lt h
  have hle := Submodule.finrank_le L
  omega

private lemma row_compat (hR : IsRootSet R) (ha : IsLeviSpace R a) (hK : K ∈ leviSpaces R a)
    (ht : IsRootSet (rootsAt R K)) (hat : IsLeviSpace (rootsAt R K) a)
    (hc : centralSpace (rootsAt R K) = K)
    (hi : leviSpaces (rootsAt R K) a = (leviSpaces R a).filter (K ≤ ·))
    {s : Submodule ℝ E → Submodule ℝ E → logFunctions (rootsAt R K) a}
    (hr : IsProjectedTable R a q t r) (hs : IsProjectedTable (rootsAt R K) a q t s) :
    LeviRowCompatibility.{u,v} R (rootsAt R K) a K r s := by
  intro H Y hY
  have hsub : rootsAt R K ⊆ R := Finset.filter_subset _ _
  have hforms := ((germRestriction.{u,v} R a hR ha).2 _ hsub ht hat).1
  let X := restrictRegular hforms H
  have hx : X.val = H.val := by unfold X restrictRegular; rfl
  have hd : (Y - X.val).val ∈ centralSpace (rootsAt R K) := by rw [hx, hc]; exact hY
  obtain ⟨hy, hy'⟩ := (germRestriction.{u,v} (rootsAt R K) a ht hat).1 X Y hd
  have hm (L : Submodule ℝ E) (hL : L ∈ leviSpaces (rootsAt R K) a) :
      L ∈ leviSpaces R a ∧ K ≤ L := Finset.mem_filter.mp (hi ▸ hL)
  have he (L : Submodule ℝ E) (hL : L ∈ leviSpaces (rootsAt R K) a)
      (J : Submodule ℝ E) (hJ : J ∈ leviSpaces (rootsAt R K) a) (hj : J ≤ L) :
      (s L J).val ⟨Y, hy⟩ = (r L J).val H := by
    rw [hy' (s L J), hs L hL J hJ hj, hr L (hm L hL).1 J (hm J hJ).1 hj]
    exact same_sum (q := q) (t := t) (hm J hJ).2 L H X hx
  have hi' := same_row hi ⟨Y, hy⟩ H he
  refine ⟨hy, hi', ?_⟩
  intro D _ _ d
  have hkt : K ∈ leviSpaces (rootsAt R K) a := by
    rw [hi]
    exact Finset.mem_filter.mpr ⟨hK, le_rfl⟩
  change (expansionSign a K * (inverseRow (rootsAt R K) a s K).val ⟨Y,hy⟩) • d =
    (expansionSign a K * (inverseRow R a r K).val H) • d
  rw [hi' K hkt]

theorem germLevi (R : Finset E) (a : Submodule ℝ E) : GermLeviStatement.{u,v} R a := by
  intro hR ha q t
  refine ⟨table_exists hR ha, ?_⟩
  intro K hK
  obtain ⟨ht, hat, hc, hi⟩ := levi_interval hR ha hK
  exact ⟨ht, hat, hc, hi, table_exists ht hat,
    fun _ _ hr hs => row_compat hR ha hK ht hat hc hi hr hs⟩

end Langlands.Stabilization.Local.WeightedReal.LogGerms
