import Langlands.Representation.RealReductive.ParabolicRefinementLevi
import Langlands.Representation.RealReductive.ParabolicRefinementNilradical
import Langlands.Representation.RealReductive.LanglandsDecompositionProof
import Langlands.Representation.RealReductive.ParabolicRootTrace

/-! # Parabolic pairs of the full Levi and its zero slice -/

set_option autoImplicit false
noncomputable section

namespace Langlands.RealReductive.ParabolicPair

open private commute_of_sub_splitProj traceForm_eq_zero_of_mem_rootSpace from
  Langlands.Representation.RealReductive.ZeroLeviMinimalPair

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  (P : ParabolicPair R) (Q : ParabolicPair P.leviGroup)

theorem splitPart_le_fullLeviPair : P.splitPart ≤ Q.splitPart := by
  intro X hx
  exact Q.mem_splitPart X (P.mem_leviGroup_lieAlgebra.mpr (P.splitPart_le_leviLie hx))
    (P.dagger_eq X hx) fun Y hy _ => ((P.mem_leviGroup_lieAlgebra.mp hy).2 X hx).symm

private theorem fullLeviPair_sub_proj {X : A} (hx : X ∈ Q.splitPart) :
    X - P.splitProj X ∈ Q.splitPart ⊓ LinearMap.ker P.splitProj := by
  refine ⟨Q.splitPart.sub_mem hx (P.splitPart_le_fullLeviPair Q (P.splitProj_mem X)), LinearMap.mem_ker.mpr ?_⟩
  rw [map_sub, P.splitProj_of_mem (P.splitProj_mem X), sub_self]

/-- Remove the outer split component from a parabolic pair of the full Levi. -/
def sliceParabolic : ParabolicPair P.zeroLevi where
  splitPart := Q.splitPart ⊓ LinearMap.ker P.splitProj
  splitPart_le _ h := P.mem_zeroLevi_lieAlgebra_iff_splitProj_eq_zero.mpr
    ⟨P.mem_leviGroup_lieAlgebra.mp (Q.splitPart_le h.1), h.2⟩
  dagger_eq X h := Q.dagger_eq X h.1
  commute X h Y k := Q.commute X h.1 Y k.1
  mem_splitPart X hX hd hc := by
    obtain ⟨hXL, hp⟩ := P.mem_zeroLevi_lieAlgebra_iff_splitProj_eq_zero.mp hX
    refine ⟨Q.mem_splitPart X (P.mem_leviGroup_lieAlgebra.mpr hXL) hd (fun Y hY hSY => ?_), hp⟩
    have hY₀ := P.mem_zeroLevi_lieAlgebra.mpr
      (P.sub_splitProj_mem_zeroLeviLieAlgebra (P.mem_leviGroup_lieAlgebra.mp hY))
    have hXY₀ : Commute X (Y - P.splitProj Y) := hc _ hY₀ fun H hH =>
      (show Commute H Y from hSY H hH.1).sub_right
        (Q.commute H hH.1 _ (P.splitPart_le_fullLeviPair Q (P.splitProj_mem Y)))
    simpa only [sub_add_cancel] using (hXY₀.add_right (hXL.2 _ (P.splitProj_mem Y))).eq
  regular := Q.regular - P.splitProj Q.regular
  regular_mem := P.fullLeviPair_sub_proj Q Q.regular_mem
  regular_spec Y hY hc H hH := by
    have hYL := (P.mem_zeroLevi_lieAlgebra_iff_splitProj_eq_zero.mp hY).1
    exact Q.regular_spec Y (P.mem_leviGroup_lieAlgebra.mpr hYL)
      (commute_of_sub_splitProj P hYL hc) H hH.1

local notation "T" => P.sliceParabolic Q
local notation "S" => P.refinement (P.sliceParabolic Q)

theorem refinement_sliceParabolic_splitPart : (S).splitPart = Q.splitPart := by
  refine le_antisymm (sup_le inf_le_left (P.splitPart_le_fullLeviPair Q)) fun X hx => ?_
  exact Submodule.mem_sup.mpr ⟨_, P.fullLeviPair_sub_proj Q hx, _, P.splitProj_mem X, sub_add_cancel _ _⟩

theorem sliceParabolic_nilradical : (T).nilradical = Q.nilradical := by
  have hm : Q.nilradical ≤ P.zeroLevi.lieAlgebra.toSubmodule := by
    refine iSup₂_le fun α ha X hx => ?_
    have hl := P.mem_leviGroup_lieAlgebra.mp (Q.mem_rootSpace.mp hx).1
    exact P.mem_zeroLevi_lieAlgebra.mpr ⟨hl.1,
      (P.mem_zeroLeviLieAlgebra ⟨X, hl.1⟩).mpr fun H hH => ⟨(hl.2 H hH).eq,
        traceForm_eq_zero_of_mem_rootSpace Q ha.1.1 hx ⟨H, P.splitPart_le_fullLeviPair Q hH⟩⟩⟩
  rw [Q.nilradical_eq_positiveLieAdEigenspaces_of_openChamber fun _ h => h.2] at hm
  rw [(T).nilradical_eq_positiveLieAdEigenspaces_of_openChamber fun _ h => h.2,
    Q.nilradical_eq_positiveLieAdEigenspaces_of_openChamber fun _ h => h.2]
  apply le_antisymm
  · refine iSup₂_le fun μ hμ => le_iSup₂_of_le μ hμ ?_
    intro X hx
    have hL := (P.mem_zeroLevi_lieAlgebra_iff_splitProj_eq_zero.mp hx.1).1
    refine ⟨P.mem_leviGroup_lieAlgebra.mpr hL, ?_⟩
    have h := Module.End.mem_eigenspace_iff.mp hx.2
    change (Q.regular - P.splitProj Q.regular) * X - X * (Q.regular - P.splitProj Q.regular) = μ • X at h
    rw [sub_mul, mul_sub, (hL.2 _ (P.splitProj_mem Q.regular)).eq, sub_sub_sub_cancel_right] at h
    exact Module.End.mem_eigenspace_iff.mpr h
  · refine iSup₂_le fun μ hμ => le_iSup₂_of_le μ hμ ?_
    intro X hx
    have hL := P.mem_leviGroup_lieAlgebra.mp hx.1
    refine ⟨hm (Submodule.mem_iSup_of_mem μ (Submodule.mem_iSup_of_mem hμ hx)), ?_⟩
    apply Module.End.mem_eigenspace_iff.mpr
    change (Q.regular - P.splitProj Q.regular) * X - X * (Q.regular - P.splitProj Q.regular) = μ • X
    rw [sub_mul, mul_sub, (hL.2 _ (P.splitProj_mem Q.regular)).eq, sub_sub_sub_cancel_right]
    exact Module.End.mem_eigenspace_iff.mp hx.2

theorem sliceParabolic_rho (X : (T).splitPart) :
    (T).rho X = Q.rho ⟨X, X.2.1⟩ := by
  let E := LinearEquiv.ofEq _ _ (P.sliceParabolic_nilradical Q)
  have he : E.conj ((T).nilradicalSplitAd X) = Q.nilradicalSplitAd ⟨X, X.2.1⟩ := by
    ext Y
    rw [LinearEquiv.conj_apply_apply]
    change ((T).nilradicalSplitAd X (E.symm Y) : A) = (Q.nilradicalSplitAd ⟨X, X.2.1⟩ Y : A)
    rw [coe_nilradicalSplitAd, coe_nilradicalSplitAd]
    rfl
  have h := LinearMap.trace_conj' ((T).nilradicalSplitAd X) E
  rw [he, Q.trace_nilradicalAd, (T).trace_nilradicalAd] at h
  exact (mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0) h).symm

/-- The two nilradicals have exactly the same image in the ambient group. -/
theorem sliceParabolic_nilradicalSubgroup :
    (T).nilradicalSubgroup.map P.zeroLeviSubgroup.subtype =
      Q.nilradicalSubgroup.map P.leviSubgroup.subtype := by
  have he (X : (T).nilradical) (Y : Q.nilradical) (h : (X : A) = Y) :
      ((T).nilradicalExpHomeomorph X).val.val = (Q.nilradicalExpHomeomorph Y).val.val := by
    apply R.toUnits_injective
    change P.zeroLevi.toUnits _ = P.leviGroup.toUnits _
    rw [(T).toUnits_nilradicalExpHomeomorph, Q.toUnits_nilradicalExpHomeomorph, h]
  ext g
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨X, hX⟩ := (T).nilradicalExpHomeomorph.surjective ⟨x, hx⟩
    let Y : Q.nilradical := ⟨X, P.sliceParabolic_nilradical Q ▸ X.prop⟩
    refine ⟨_, (Q.nilradicalExpHomeomorph Y).prop, ?_⟩
    exact (he X Y rfl).symm.trans (congrArg (fun z => z.val.val) hX)
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨Y, hY⟩ := Q.nilradicalExpHomeomorph.surjective ⟨y, hy⟩
    let X : (T).nilradical := ⟨Y, (P.sliceParabolic_nilradical Q).symm ▸ Y.prop⟩
    refine ⟨_, ((T).nilradicalExpHomeomorph X).prop, ?_⟩
    exact (he X Y rfl).trans (congrArg (fun z => z.val.val) hY)

theorem leviSubgroup_le_of_fullLeviPair (D : ParabolicPair R) (h : D.splitPart = Q.splitPart) :
    D.leviSubgroup ≤ P.leviSubgroup := by
  intro g hg H hH
  exact hg H (h.symm ▸ P.splitPart_le_fullLeviPair Q hH)

/-- Identify the full centralizers computed inside the outer Levi and in the ambient group. -/
def fullLeviPairEquiv (D : ParabolicPair R) (h : D.splitPart = Q.splitPart) :
    Q.leviSubgroup ≃ₜ* D.leviSubgroup where
  toFun g := ⟨g.val.val, fun H hH => g.prop H (h ▸ hH)⟩
  invFun g := ⟨⟨g.val, P.leviSubgroup_le_of_fullLeviPair Q D h g.prop⟩,
    fun H hH => g.prop H (h.symm ▸ hH)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

private theorem mem_zeroLevi_of_fullLeviPair_iff (D : ParabolicPair R)
    (h : D.splitPart = Q.splitPart) (g : G) :
    g ∈ D.zeroLeviSubgroup ↔ ∃ hg : g ∈ P.leviSubgroup,
      (⟨g, hg⟩ : P.leviSubgroup) ∈ Q.zeroLeviSubgroup := by
  let e := P.fullLeviPairEquiv Q D h
  constructor
  · rintro ⟨hg, hχ⟩
    refine ⟨_, (e.symm ⟨g, hg⟩).prop, fun χ hc => ?_⟩
    exact hχ (χ.comp e.symm.toMonoidHom) (hc.comp e.symm.continuous)
  · rintro ⟨hg, hz, hχ⟩
    refine ⟨(e ⟨⟨g, hg⟩, hz⟩).prop, fun χ hc => ?_⟩
    exact hχ (χ.comp e.toMonoidHom) (hc.comp e.continuous)

/-- The corresponding zero Levis have the same elements of the ambient group. -/
def fullLeviPairZeroEquiv (D : ParabolicPair R) (h : D.splitPart = Q.splitPart) :
    Q.zeroLeviSubgroup ≃ₜ* D.zeroLeviSubgroup where
  toFun g := ⟨g.val.val, (P.mem_zeroLevi_of_fullLeviPair_iff Q D h _).mpr ⟨g.val.prop, g.prop⟩⟩
  invFun g := ⟨⟨g.val, ((P.mem_zeroLevi_of_fullLeviPair_iff Q D h _).mp g.prop).choose⟩,
    ((P.mem_zeroLevi_of_fullLeviPair_iff Q D h _).mp g.prop).choose_spec⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

/-- Removing the split factor preserves the zero Levi of the inner pair. -/
def sliceParabolicZeroEquiv : Q.zeroLeviSubgroup ≃ₜ* (T).zeroLeviSubgroup where
  toMulEquiv := (P.fullLeviPairZeroEquiv Q (S) (P.refinement_sliceParabolic_splitPart Q)).toMulEquiv.trans
    (P.refinementZeroLeviEquiv (T)).symm
  continuous_toFun := ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _
  continuous_invFun := ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _

@[simp] theorem coe_sliceParabolicZeroEquiv (m : Q.zeroLeviSubgroup) :
    (P.sliceParabolicZeroEquiv Q m).val.val = m.val.val := rfl

theorem refinement_parabolicSubgroup_le (U : ParabolicPair P.zeroLevi) (hR : R.IsInnerType) :
    (P.refinement U).parabolicSubgroup ≤ P.parabolicSubgroup := by
  rw [← (langlandsDecomposition A G R _ hR).1, ← (langlandsDecomposition A G R P hR).1]
  refine sup_le (le_trans ?_ P.leviSubgroup_le_inductionSubgroup) ?_
  · intro g hg H hH
    exact hg H (show H ∈ U.splitPart ⊔ P.splitPart from Submodule.mem_sup_right hH)
  · intro g hg
    change g ∈ ((P.refinement U).nilradicalSubgroup : Set G) at hg
    rw [P.refinement_nilradicalSubgroup U] at hg
    obtain ⟨_, ⟨x, _, rfl⟩, y, hy, rfl⟩ := hg
    exact P.inductionSubgroup.mul_mem (P.zeroLeviSubgroup_le_inductionSubgroup x.prop)
      (P.nilradicalSubgroup_le_inductionSubgroup hy)

end Langlands.RealReductive.ParabolicPair
