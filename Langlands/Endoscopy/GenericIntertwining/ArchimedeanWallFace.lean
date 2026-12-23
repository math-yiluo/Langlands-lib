import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallRefinement
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallHeight
import Langlands.Representation.RealReductive.CuspidalStagesConstruction
import Langlands.Representation.RealReductive.ParabolicLeviRestriction

/-! # The common face of chambers separated by one root line -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall

open Langlands.RealReductive Langlands.LinearLieGroup
open scoped Pointwise

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P Q L : ParabolicPair R} {w : WeylLift P Q} {H : P.splitPart}
  {α : Module.Dual ℝ P.splitPart} {Y : P.splitPart}

/-- A point in the positive span of the two regular elements on which
all inversions vanish. -/
structure FacePoint (w : WeylLift P Q) (Y : P.splitPart) : Prop where
  between : ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
    Y = a • P.regularElement + b • w.split Q.regularElement
  vanishes : ∀ β ∈ w.inversions, β Y = 0

namespace FacePoint

theorem exists_of_inversions (hne : w.inversions.Nonempty)
    (hi : ∀ β ∈ w.inversions, β ∈ ℝ ∙ α) : ∃ Y, FacePoint w Y := by
  obtain ⟨β, hβ⟩ := hne
  let a := -β (w.split Q.regularElement)
  let b := β P.regularElement
  let Y := a • P.regularElement + b • w.split Q.regularElement
  refine ⟨Y, ⟨a, b, neg_pos.mpr hβ.2, hβ.1.2, rfl⟩, ?_⟩
  have hv : β Y = 0 := by
    simp only [Y, a, b, map_add, map_smul, smul_eq_mul]
    ring
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp (hi β hβ)
  have hr0 : r ≠ 0 := by
    rintro rfl
    exact hβ.1.1.1 (hr.symm.trans (zero_smul _ _))
  rw [← hr, LinearMap.smul_apply, smul_eq_mul] at hv
  have hz := (mul_eq_zero.mp hv).resolve_left hr0
  intro γ hγ
  obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp (hi γ hγ)
  rw [LinearMap.smul_apply, hz, smul_zero]

variable (h : FacePoint w Y)

include h in
theorem positive (β : Module.Dual ℝ P.splitPart) (hβ : β ∈ P.positiveRoots) :
    β ∈ w.inversions ∨ 0 < β Y := by
  obtain ⟨a, b, ha, hb, e⟩ := h.between
  rcases lt_or_ge (β (w.split Q.regularElement)) 0 with hneg | hpos
  · exact .inl ⟨hβ, hneg⟩
  right
  rw [e, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  exact add_pos_of_pos_of_nonneg (mul_pos ha hβ.2) (mul_nonneg hb.le hpos)

include h in
theorem closed_left (β : Module.Dual ℝ P.splitPart) (hβ : β ∈ P.positiveRoots) : 0 ≤ β Y := by
  rcases h.positive β hβ with he | hp
  · exact (h.vanishes β he).symm.le
  exact hp.le

include h in
theorem closed_right (β : Module.Dual ℝ Q.splitPart) (hβ : β ∈ Q.positiveRoots) :
    0 ≤ β (w.split.symm Y) := by
  by_cases hn : β (w.split.symm P.regularElement) < 0
  · have hi : -w.split.symm.dualMap β ∈ w.inversions := by
      refine ⟨⟨P.isRoot_neg (w.isRoot_split hβ.1), neg_pos.mpr hn⟩, ?_⟩
      change -(β (w.split.symm (w.split Q.regularElement))) < 0
      rw [w.split.symm_apply_apply]
      exact neg_neg_of_pos hβ.2
    exact (neg_eq_zero.mp (show -(β (w.split.symm Y)) = 0 from h.vanishes _ hi)).symm.le
  obtain ⟨a, b, ha, hb, e⟩ := h.between
  rw [e, map_add, map_smul, map_smul, w.split.symm_apply_apply, map_add, map_smul,
    map_smul, smul_eq_mul, smul_eq_mul]
  exact add_nonneg (mul_nonneg ha.le (le_of_not_gt hn)) (mul_pos hb hβ.2).le

include h in
theorem mem_outer (N : P.splitPart) (hn : ∀ β ∈ w.inversions, β N = 0) :
    (N : 𝔸) ∈ (P.coarseningAt Y).splitPart := by
  refine ⟨N.property, ?_⟩
  intro Z hZ hc
  have hz : Z ∈ ⨆ (β : Module.Dual ℝ P.splitPart) (_ : β Y = 0), P.rootSpace β := by
    rw [← P.lieAdEigenspace_eq_iSup_rootSpace]
    refine ⟨hZ, Module.End.mem_eigenspace_iff.mpr ?_⟩
    rw [zero_smul]
    exact sub_eq_zero.mpr hc
  have he (β : Module.Dual ℝ P.splitPart) (hb : β ∈ P.positiveRoots) (hy : β Y = 0) :
      β N = 0 := hn β ((h.positive β hb).resolve_right (not_lt.mpr hy.le))
  have hl : (⨆ (β : Module.Dual ℝ P.splitPart) (_ : β Y = 0), P.rootSpace β) ≤
      LinearMap.ker (adOp (N : 𝔸)) := by
    refine iSup₂_le fun β hy X hX => LinearMap.mem_ker.mpr ?_
    change (N : 𝔸) * X - X * (N : 𝔸) = 0
    rw [(P.mem_rootSpace.mp hX).2 N]
    by_cases hzero : X = 0
    · rw [hzero, smul_zero]
    by_cases hb : β = 0
    · rw [hb, LinearMap.zero_apply, zero_smul]
    have hr : P.IsRoot β := ⟨hb, (P.rootSpace β).ne_bot_iff.mpr ⟨X, hX, hzero⟩⟩
    suffices hβ : β N = 0 by rw [hβ, zero_smul]
    rcases lt_or_gt_of_ne (P.isRoot_apply_regularElement_ne_zero hr) with hneg | hpos
    · apply neg_eq_zero.mp
      exact he (-β) ⟨P.isRoot_neg hr, neg_pos.mpr hneg⟩ (by rw [LinearMap.neg_apply, hy, neg_zero])
    exact he β ⟨hr, hpos⟩ hy
  exact sub_eq_zero.mp (LinearMap.mem_ker.mp (hl hz))

include h in
theorem inner_line (hd : P.IsTraceDual α H) (hi : ∀ β ∈ w.inversions, β ∈ ℝ ∙ α)
    (X : P.splitPart) (hx : (X : 𝔸) ∈ (P.coarseningAt Y).zeroLevi.lieAlgebra) : X ∈ ℝ ∙ H := by
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff (ℝ ∙ H) X).mp
  intro η hη
  obtain ⟨N, hN⟩ := P.exists_isTraceDual_of_linearForm η
  have hn : α N = 0 := by
    rw [← hd N, traceForm_comm, hN]
    exact (Submodule.mem_dualAnnihilator η).mp hη H (Submodule.mem_span_singleton_self H)
  have ho : (N : 𝔸) ∈ (P.coarseningAt Y).splitPart := by
    apply h.mem_outer
    intro β hβ
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp (hi β hβ)
    rw [LinearMap.smul_apply, hn, smul_zero]
  obtain ⟨hxg, hxz⟩ := (P.coarseningAt Y).mem_zeroLevi_lieAlgebra.mp hx
  rw [← hN X, traceForm_comm]
  exact (((P.coarseningAt Y).mem_zeroLeviLieAlgebra ⟨_, hxg⟩).mp hxz N ho).2

private theorem nil_of_positive_ray {A B : ParabolicPair R} {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (he : r • A.regular = s • B.regular) : A.nilradical = B.nilradical := by
  have hA : ∀ β ∈ A.positiveRoots, 0 < β (r • A.regularElement) := by
    intro β hβ
    rw [map_smul, smul_eq_mul]
    exact mul_pos hr hβ.2
  have hB : ∀ β ∈ B.positiveRoots, 0 < β (s • B.regularElement) := by
    intro β hβ
    rw [map_smul, smul_eq_mul]
    exact mul_pos hs hβ.2
  rw [A.nilradical_eq_positiveLieAdEigenspaces_of_openChamber hA,
    B.nilradical_eq_positiveLieAdEigenspaces_of_openChamber hB]
  rw [show ((r • A.regularElement : A.splitPart) : 𝔸) = (s • B.regularElement : B.splitPart) from he]

private theorem opposite_restriction (hL : L.splitPart ≤ P.splitPart)
    (hQ : L.splitPart ≤ Q.splitPart) {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (e : r • P.regular + s • Q.regular ∈ L.splitPart) :
    (L.zeroLeviParabolic Q hQ).oppositePair.nilradical = (L.zeroLeviParabolic P hL).nilradical := by
  apply nil_of_positive_ray hs hr
  have he := L.splitProj_of_mem e
  rw [map_add, map_smul, map_smul] at he
  change s • -(Q.regular - L.splitProj Q.regular) = r • (P.regular - L.splitProj P.regular)
  rw [smul_neg, smul_sub, smul_sub]
  rw [neg_sub, sub_eq_sub_iff_add_eq_add, add_comm, he]

include h in
set_option maxHeartbeats 1000000 in
theorem refinements (hw : w.rep = 1) (hd : P.IsTraceDual α H)
    (hi : ∀ β ∈ w.inversions, β ∈ ℝ ∙ α) :
    ∃ T : ParabolicPair (P.coarseningAt Y).zeroLevi,
      Refines Q (P.coarseningAt Y) T ∧ Refines P (P.coarseningAt Y) T.oppositePair ∧
      ∀ X : T.splitPart, (X : 𝔸) ∈ ℝ ∙ (H : 𝔸) := by
  have eQ (X : Q.splitPart) : (w.split X : 𝔸) = X := by rw [w.split_eq_ad, hw, inv_one, R.ad_one]
  have eP (X : P.splitPart) : (w.split.symm X : 𝔸) = X := by rw [w.split_symm_eq_ad, hw, R.ad_one]
  have he : P.splitPart = Q.splitPart := by
    apply le_antisymm
    · intro X hX
      rw [← show (w.split.symm ⟨X, hX⟩ : 𝔸) = X from eP _]
      exact (w.split.symm ⟨X, hX⟩).property
    · intro X hX
      rw [← show (w.split ⟨X, hX⟩ : 𝔸) = X from eQ _]
      exact (w.split ⟨X, hX⟩).property
  let L := P.coarseningAt Y
  have hL : L.splitPart ≤ P.splitPart := P.coarseningAt_splitPart_le Y
  have hQ : L.splitPart ≤ Q.splitPart := hL.trans he.le
  let T := L.zeroLeviParabolic Q hQ
  have hq : Refines Q L T := by
    refine ⟨L.refinement_zeroLeviParabolic_splitPart Q hQ,
      L.refinement_zeroLeviParabolic_nilradical Q hQ ?_⟩
    have e : Submodule.inclusion hQ L.regularElement = w.split.symm Y := Subtype.ext (eP Y).symm
    rw [e]
    exact h.closed_right
  refine ⟨T, hq, ?_, ?_⟩
  · obtain ⟨r, s, hr, hs, e⟩ := h.between
    have hy : r • P.regular + s • Q.regular ∈ L.splitPart := by
      have ee : (Y : 𝔸) = r • P.regular + s • (w.split Q.regularElement : 𝔸) := congrArg Subtype.val e
      rw [eQ] at ee
      rw [← show (Y : 𝔸) = r • P.regular + s • Q.regular from ee]
      exact L.regular_mem
    refine ⟨?_, ?_⟩
    · exact (L.refinement_splitPart T.oppositePair).trans
        ((L.refinement_splitPart T).symm.trans (hq.split.trans he.symm))
    · rw [L.refinement_nilradical, opposite_restriction hL hQ hr hs hy,
        ← L.refinement_nilradical]
      exact L.refinement_zeroLeviParabolic_nilradical P hL h.closed_left
  · intro X
    let X' : P.splitPart := w.split (hq.splitIn X)
    have ex : (X' : 𝔸) = X := (eQ _).trans (hq.coe_splitIn X)
    have hx : (X' : 𝔸) ∈ L.zeroLevi.lieAlgebra := by rw [ex]; exact T.splitPart_le X.property
    obtain ⟨r, er⟩ := Submodule.mem_span_singleton.mp (h.inner_line hd hi X' hx)
    exact Submodule.mem_span_singleton.mpr ⟨r, (congrArg Subtype.val er).trans ex⟩

end FacePoint

theorem exists_refinements (hw : w.rep = 1) (hd : P.IsTraceDual α H)
    (hne : w.inversions.Nonempty) (hi : ∀ β ∈ w.inversions, β ∈ ℝ ∙ α) :
    ∃ (L : ParabolicPair R) (T : ParabolicPair L.zeroLevi),
      Refines Q L T ∧ Refines P L T.oppositePair ∧ ∀ X : T.splitPart, (X : 𝔸) ∈ ℝ ∙ (H : 𝔸) := by
  obtain ⟨Y, hY⟩ := FacePoint.exists_of_inversions hne hi
  exact ⟨P.coarseningAt Y, hY.refinements hw hd hi⟩

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall
