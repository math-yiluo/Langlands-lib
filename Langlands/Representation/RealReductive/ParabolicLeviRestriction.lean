import Langlands.Representation.RealReductive.LanglandsClassification.ParabolicOpenChamber
import Langlands.Representation.RealReductive.ParabolicRefinement

/-! # Restriction of a parabolic pair to a larger zero Levi -/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive.ParabolicPair

open private sub_splitProj_mem zeroLeviSplit_le commute_of_sub_splitProj
  from Langlands.Representation.RealReductive.ZeroLeviMinimalPair

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  (P S : ParabolicPair R) (hle : P.splitPart ≤ S.splitPart)

/-- The parabolic pair inside the larger zero Levi. Project the split
component and the regular element of `S` along the split component of `P`. -/
def zeroLeviParabolic : ParabolicPair P.zeroLevi where
  splitPart := S.splitPart ⊓ LinearMap.ker P.splitProj
  splitPart_le := zeroLeviSplit_le S P hle
  dagger_eq X hX := S.dagger_eq X hX.1
  commute X hX Y hY := S.commute X hX.1 Y hY.1
  mem_splitPart X hX hd hc := by
    obtain ⟨hXL, hp⟩ := P.mem_zeroLevi_lieAlgebra_iff_splitProj_eq_zero.mp hX
    refine ⟨S.mem_splitPart X hXL.1 hd (fun Y hY hSY => ?_), hp⟩
    have hYL : Y ∈ P.leviLie := ⟨hY, fun H hH => (hSY H (hle hH)).symm⟩
    have hY₀ := P.mem_zeroLevi_lieAlgebra.mpr (P.sub_splitProj_mem_zeroLeviLieAlgebra hYL)
    have hcomm (H : A) (hH : H ∈ S.splitPart ⊓ LinearMap.ker P.splitProj) :
        Commute H (Y - P.splitProj Y) :=
      (show Commute H Y from hSY H hH.1).sub_right
        (S.commute H hH.1 _ (hle (P.splitProj_mem Y)))
    have hXY₀ : Commute X (Y - P.splitProj Y) := hc _ hY₀ (fun H hH => hcomm H hH)
    have hXYa : Commute X (P.splitProj Y) := (P.mem_leviLie.mp hXL).2 _ (P.splitProj_mem Y)
    simpa only [sub_add_cancel] using (hXY₀.add_right hXYa).eq
  regular := S.regular - P.splitProj S.regular
  regular_mem := sub_splitProj_mem S P hle S.regular_mem
  regular_spec Y hY hc H hH := by
    have hYL := (P.mem_zeroLevi_lieAlgebra_iff_splitProj_eq_zero.mp hY).1
    exact S.regular_spec Y hYL.1 (commute_of_sub_splitProj P hYL hc) H hH.1

theorem refinement_zeroLeviParabolic_splitPart :
    (P.refinement (P.zeroLeviParabolic S hle)).splitPart = S.splitPart := by
  rw [P.refinement_splitPart]
  refine le_antisymm (sup_le inf_le_left hle) fun X hX => ?_
  exact Submodule.mem_sup.mpr
    ⟨X - P.splitProj X, sub_splitProj_mem S P hle hX, P.splitProj X, P.splitProj_mem X,
      sub_add_cancel _ _⟩

/-- The split rank of the pair inside the larger Levi is the difference of the
split ranks of the two ambient pairs. -/
theorem finrank_zeroLeviParabolic_splitPart :
    Module.finrank ℝ (P.zeroLeviParabolic S hle).splitPart + Module.finrank ℝ P.splitPart =
      Module.finrank ℝ S.splitPart := by
  rw [← Module.finrank_prod, (P.refinementSplitEquiv (P.zeroLeviParabolic S hle)).finrank_eq,
    P.refinement_zeroLeviParabolic_splitPart S hle]

local notation "Q" => P.zeroLeviParabolic S hle
local notation "S₁" => P.refinement (P.zeroLeviParabolic S hle)

/-- The refinement recovers the original nilradical when the outer regular
element lies in the closed positive chamber of the original split component. -/
theorem refinement_zeroLeviParabolic_nilradical
    (hclosed : ∀ α ∈ S.positiveRoots, 0 ≤ α (Submodule.inclusion hle P.regularElement)) :
    (S₁).nilradical = S.nilradical := by
  let e := LinearEquiv.ofEq ((S₁).splitPart) S.splitPart
    (P.refinement_zeroLeviParabolic_splitPart S hle)
  let H := e (S₁).regularElement
  have hH (α : Module.Dual ℝ S.splitPart) (hα : α ∈ S.positiveRoots) : 0 < α H := by
    let β := α.comp e.toLinearMap
    have hspaces : (S₁).rootSpace β = S.rootSpace α := by
      ext Y
      rw [(S₁).mem_rootSpace, S.mem_rootSpace]
      apply and_congr_right
      intro _
      constructor
      · intro hY X
        obtain ⟨X, rfl⟩ := e.surjective X
        exact hY X
      · intro hY X
        exact hY (e X)
    have hβ : (S₁).rootSpace β ≠ ⊥ := hspaces.symm ▸ hα.1.2
    change 0 < β (S₁).regularElement
    apply (P.pos_regularElement_refinement_iff Q hβ).mpr
    have houter : β (P.refinementSplitEquiv Q (0, P.regularElement)) =
        α (Submodule.inclusion hle P.regularElement) := by
      change α (e (P.refinementSplitEquiv Q (0, P.regularElement))) = _
      congr 1
      apply Subtype.ext
      change (P.refinementSplitEquiv Q (0, P.regularElement) : A) = (P.regularElement : A)
      rw [P.coe_refinementSplitEquiv]
      exact zero_add _
    rcases (hclosed α hα).eq_or_lt with he | hp
    · have hzero : α (Submodule.inclusion hle P.regularElement) = 0 := he.symm
      obtain ⟨Y, hY, hY0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hα.1.2
      obtain ⟨hYg, hYα⟩ := S.mem_rootSpace.mp hY
      have hYH : P.regular * Y = Y * P.regular := by
        have h := hYα (Submodule.inclusion hle P.regularElement)
        rw [hzero, zero_smul] at h
        exact sub_eq_zero.mp h
      have hvanish (X : P.splitPart) : α (Submodule.inclusion hle X) = 0 := by
        have h := hYα (Submodule.inclusion hle X)
        change (X : A) * Y - Y * X = _ at h
        rw [P.regular_spec Y hYg hYH X X.property, sub_self] at h
        exact (smul_eq_zero.mp h.symm).resolve_right hY0
      let a : P.splitPart := ⟨P.splitProj S.regular, P.splitProj_mem _⟩
      have hinner : e (P.refinementSplitEquiv Q ((Q).regularElement, 0)) =
          S.regularElement - Submodule.inclusion hle a := by
        apply Subtype.ext
        change (P.refinementSplitEquiv Q ((Q).regularElement, 0) : A) =
          S.regular - P.splitProj S.regular
        rw [P.coe_refinementSplitEquiv]
        change S.regular - P.splitProj S.regular + 0 = S.regular - P.splitProj S.regular
        exact add_zero _
      right
      refine ⟨houter.trans hzero, ?_⟩
      change 0 < α (e (P.refinementSplitEquiv Q ((Q).regularElement, 0)))
      rw [hinner, map_sub, hvanish, sub_zero]
      exact hα.2
    · exact Or.inl (houter ▸ hp)
  rw [(S₁).nilradical_eq_positiveLieAdEigenspaces_of_openChamber fun _ h => h.2,
    S.nilradical_eq_positiveLieAdEigenspaces_of_openChamber hH]
  rfl

end Langlands.RealReductive.ParabolicPair
