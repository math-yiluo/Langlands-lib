import Langlands.Representation.RealReductive.FullLeviParabolic
import Langlands.Representation.RealReductive.ChamberPointParabolic
import Langlands.Representation.RealReductive.LanglandsClassification.LanglandsParameterTraceDual
import Langlands.Representation.RealReductive.ParabolicInductionCongruence
import Langlands.Representation.RealReductive.ReductiveRealizationHarishChandraActions
import Langlands.Representation.RealReductive.RefinedStandardInductionStatement

/-! # Construction of the two parabolic stages of cuspidal induction -/

set_option autoImplicit false
noncomputable section

namespace Langlands.RealReductive.ParabolicPair

open private centralSplitPartAt from Langlands.Representation.RealReductive.ChamberPointParabolic

universe u v w

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  (P : ParabolicPair R) (ν : P.ComplexDual)

/-- The parabolic pair defined by an arbitrary point of a split component. -/
def coarseningAt (H : P.splitPart) : ParabolicPair R where
  splitPart := centralSplitPartAt P H
  splitPart_le _ h := P.splitPart_le h.1
  dagger_eq X h := P.dagger_eq X h.1
  commute X h Y k := P.commute X h.1 Y k.1
  mem_splitPart X hx hd hc := by
    have hX (Y : A) (hy : Y ∈ R.lieAlgebra) (h : Commute (H : A) Y) : Commute X Y :=
      hc Y hy fun _ ha => ha.2 Y hy h
    exact ⟨P.mem_splitPart X hx hd (fun Y hy h => hX Y hy (h H H.prop)), hX⟩
  regular := H
  regular_mem := ⟨H.prop, fun _ _ h => h⟩
  regular_spec Y hy hc X hx := hx.2 Y hy hc

theorem coarseningAt_splitPart_le (H : P.splitPart) : (P.coarseningAt H).splitPart ≤ P.splitPart :=
  fun _ h => h.1

private def negRealDual : P.splitPart :=
  (P.exists_isTraceDual_of_linearForm (-(Complex.reLm.comp
    (show P.splitPart →ₗ[ℝ] ℂ from ν)))).choose

private theorem negRealDual_spec (X : P.splitPart) :
    traceForm (P.negRealDual ν : A) (X : A) = -(ν X).re :=
  (P.exists_isTraceDual_of_linearForm (-(Complex.reLm.comp
    (show P.splitPart →ₗ[ℝ] ℂ from ν)))).choose_spec X

/-- The outer parabolic given by the trace dual of the negative real exponent. -/
def negRealParabolic : ParabolicPair R := P.coarseningAt (P.negRealDual ν)

local notation "B" => P.negRealParabolic ν

theorem negRealParabolic_spec : P.IsDefinedByNegRealExponent (B) ν := by
  refine ⟨P.coarseningAt_splitPart_le _, fun g hg X hX => hg X hX.1, ?_⟩
  have he : (B).nilradical = ⨆ (α : Module.Dual ℝ P.splitPart)
      (_ : 0 < α (P.negRealDual ν)), P.rootSpace α := by
    rw [(B).nilradical_eq_positiveLieAdEigenspaces_of_openChamber fun _ h => h.2,
      ← P.iSup_positiveLieAdEigenspace_eq]
    rfl
  rw [he]
  apply le_antisymm
  · refine iSup₂_le fun α ha => ?_
    by_cases h : P.rootSpace α = ⊥
    · rw [h]; exact bot_le
    have hn : α ≠ 0 := by intro hz; rw [hz, LinearMap.zero_apply] at ha; exact lt_irrefl _ ha
    obtain ⟨X, hx⟩ := P.exists_isTraceDual_of_linearForm α
    rw [← hx, traceForm_comm, P.negRealDual_spec, neg_pos] at ha
    exact le_iSup₂_of_le α ⟨⟨hn, h⟩, X, hx, ha⟩ le_rfl
  · refine iSup₂_le fun α ha => ?_
    obtain ⟨X, hx, hX⟩ := ha.2
    exact le_iSup₂_of_le α (by rw [← hx, traceForm_comm, P.negRealDual_spec, neg_pos]; exact hX) le_rfl

variable (L : ParabolicPair R) (hle : L.splitPart ≤ P.splitPart)

/-- Restrict a split component and its regular element to the full Levi of a coarser pair. -/
def fullLeviParabolic : ParabolicPair L.leviGroup where
  splitPart := P.splitPart
  splitPart_le X hx := L.mem_leviGroup_lieAlgebra.mpr
    ⟨P.splitPart_le hx, fun Y hy => P.commute X hx Y (hle hy)⟩
  dagger_eq X hx := P.dagger_eq X hx
  commute X hx Y hy := P.commute X hx Y hy
  mem_splitPart X hx hd hc := by
    refine P.mem_splitPart X (L.mem_leviGroup_lieAlgebra.mp hx).1 hd fun Y hy h => hc Y ?_ h
    exact L.mem_leviGroup_lieAlgebra.mpr ⟨hy, fun H hH => (show Commute H Y from h H (hle hH)).symm⟩
  regular := P.regular
  regular_mem := P.regular_mem
  regular_spec Y hy := P.regular_spec Y (L.mem_leviGroup_lieAlgebra.mp hy).1

include hle in
theorem splitPartInZeroLevi_sup : P.splitPartInZeroLevi L ⊔ L.splitPart = P.splitPart := by
  refine le_antisymm (sup_le inf_le_left hle) fun X hx => ?_
  have hl : X ∈ L.leviLie := ⟨P.splitPart_le hx, fun Y hy => P.commute X hx Y (hle hy)⟩
  have hm := L.sub_splitProj_mem_zeroLeviLieAlgebra hl
  refine Submodule.mem_sup.mpr ⟨X - L.splitProj X, ⟨P.splitPart.sub_mem hx (hle (L.splitProj_mem X)),
    ⟨⟨_, hm.1⟩, hm.2, rfl⟩⟩, _, L.splitProj_mem X, sub_add_cancel _ _⟩

theorem splitPartInZeroLevi_disjoint : Disjoint (P.splitPartInZeroLevi L) L.splitPart := by
  refine Submodule.disjoint_def.mpr fun X hx hX => ?_
  obtain ⟨Y, hy, he⟩ := hx.2
  have hm : X ∈ L.zeroLevi.lieAlgebra := he ▸ L.mem_zeroLevi_lieAlgebra.mpr ⟨Y.prop, hy⟩
  exact (L.splitProj_of_mem hX).symm.trans
    (L.mem_zeroLevi_lieAlgebra_iff_splitProj_eq_zero.mp hm).2

theorem map_zeroGroup_leviGroup :
    L.leviGroup.zeroGroup.map L.leviSubgroup.subtype = L.zeroLeviSubgroup := by
  ext g
  constructor
  · rintro ⟨m, hm, rfl⟩
    exact ⟨m.prop, hm⟩
  · rintro ⟨hg, hm⟩
    exact ⟨⟨g, hg⟩, hm, rfl⟩

private def outerExponent : (B).ComplexDual :=
  (show P.splitPart →ₗ[ℝ] ℂ from ν).comp (Submodule.inclusion (P.negRealParabolic_spec ν).1)

private theorem outerExponent_negative (α : Module.Dual ℝ (B).splitPart) (ha : α ∈ (B).positiveRoots)
    (H : (B).splitPart) (hH : (B).IsTraceDual α H) : ((P.outerExponent ν) H).re < 0 := by
  have h := ha.2
  rw [← hH, traceForm_comm] at h
  have he := P.negRealDual_spec ν ⟨H, H.prop.1⟩
  exact neg_pos.mp (he ▸ (show 0 < traceForm (P.negRealDual ν : A) (H : A) from h))

local notation "Q" => P.fullLeviParabolic (B) (And.left (negRealParabolic_spec P ν))
local notation "T" => sliceParabolic (B) (Q)
local notation "D" => refinement (B) (T)

private def innerExponent : (Q).ComplexDual :=
  let proj : P.splitPart →ₗ[ℝ] P.splitPart :=
    ((B).splitProj.comp P.splitPart.subtype).codRestrict P.splitPart
      (fun X => (P.negRealParabolic_spec ν).1 ((B).splitProj_mem X))
  (show P.splitPart →ₗ[ℝ] ℂ from ν).comp (LinearMap.id - proj)

private theorem innerExponent_apply (H : (Q).splitPart) :
    P.innerExponent ν H = ν (⟨H, H.prop⟩ -
      ⟨(B).splitProj H, (P.negRealParabolic_spec ν).1 ((B).splitProj_mem H)⟩ : P.splitPart) := rfl

private theorem innerExponent_imaginary (H : (Q).splitPart) : (P.innerExponent ν H).re = 0 := by
  rw [P.innerExponent_apply]
  have hl : (H : A) ∈ (B).leviLie := (B).mem_leviGroup_lieAlgebra.mp ((Q).splitPart_le H.prop)
  have hm := (B).sub_splitProj_mem_zeroLeviLieAlgebra hl
  have hz := ((B).mem_zeroLeviLieAlgebra _).mp hm.2 _ (B).regular_mem
  rw [← neg_eq_zero, ← P.negRealDual_spec, traceForm_comm]
  exact hz.2

private theorem innerExponent_split (H : (Q).splitPart) (h : (H : A) ∈ (B).splitPart) :
    P.innerExponent ν H = 0 := by
  rw [P.innerExponent_apply, sub_eq_zero.mpr (Subtype.ext ((B).splitProj_of_mem h).symm), map_zero]

private theorem innerExponent_zeroLevi (H : (Q).splitPart) (X : P.splitPart)
    (he : (H : A) = X) (h : (H : A) ∈ P.splitPartInZeroLevi (B)) : P.innerExponent ν H = ν X := by
  obtain ⟨Y, hy, hy'⟩ := h.2
  have hm : (H : A) ∈ (B).zeroLevi.lieAlgebra := hy' ▸ (B).mem_zeroLevi_lieAlgebra.mpr ⟨Y.prop, hy⟩
  rw [P.innerExponent_apply]
  apply congrArg ν
  apply Subtype.ext
  change (H : A) - (B).splitProj H = X
  rw [((B).mem_zeroLevi_lieAlgebra_iff_splitProj_eq_zero.mp hm).2, sub_zero, he]

private theorem fullSplit_eq : (D).splitPart = P.splitPart :=
  (B).refinement_sliceParabolic_splitPart (Q)

private def innerZeroEquiv : (Q).zeroLeviSubgroup ≃ₜ* P.zeroLeviSubgroup :=
  (B).fullLeviPairZeroEquiv (Q) P rfl

private theorem innerZero_eq : (Q).zeroLeviSubgroup.map (B).leviSubgroup.subtype =
    P.zeroLeviSubgroup := by
  ext g
  constructor
  · rintro ⟨m, hm, rfl⟩
    exact (P.innerZeroEquiv ν ⟨m, hm⟩).prop
  · intro hg
    let m := (P.innerZeroEquiv ν).symm ⟨g, hg⟩
    exact ⟨m.val, m.prop, rfl⟩

/-- The two stages determined by the negative real exponent. The full parabolic uses the
inner positive system on the vanishing directions and the outer chamber elsewhere. -/
def cuspidalStages (δ : HilbertRepresentation.{v,w} P.zeroLeviSubgroup) :
    CuspidalInductionStages P δ ν where
  refiningParabolic := B
  negRealExponent := P.negRealParabolic_spec ν
  splitPartSum := P.splitPartInZeroLevi_sup (B) (P.negRealParabolic_spec ν).1
  splitPartDisjoint := P.splitPartInZeroLevi_disjoint (B)
  leviZeroGroup := (B).map_zeroGroup_leviGroup
  leviParabolic := Q
  leviSplitPart := rfl
  leviZeroLevi := P.innerZero_eq ν
  fullParabolic := D
  fullSplitPart := P.fullSplit_eq ν
  fullZeroLevi := zeroLeviSubgroup_eq_of_splitPart_eq (P.fullSplit_eq ν)
  fullNilradical := by rw [(B).refinement_nilradicalSubgroup, (B).sliceParabolic_nilradicalSubgroup]
  onLevi := δ.comapEquiv (P.innerZeroEquiv ν)
  onFull := sameLeviCoefficient (P.fullSplit_eq ν).symm δ
  sameActionOnLevi := by
    refine ⟨LinearIsometryEquiv.refl ℂ _, fun m m' h x => ?_⟩
    exact congrArg (fun y => δ.action y x) (show m = P.innerZeroEquiv ν m' from Subtype.ext h.symm)
  sameActionOnFull := by
    refine ⟨LinearIsometryEquiv.refl ℂ _, fun m m' h x => ?_⟩
    exact congrArg (fun y => δ.action y x) (show m = Subgroup.inclusion
      (zeroLeviSubgroup_eq_of_splitPart_eq (P.fullSplit_eq ν)).le m' from Subtype.ext h.symm)
  leviExponent := P.innerExponent ν
  imaginary := P.innerExponent_imaginary ν
  leviExponentOnSplit := P.innerExponent_split ν
  leviExponentOnZeroLevi := P.innerExponent_zeroLevi ν
  refiningExponent := P.outerExponent ν
  refiningExponentRestriction H X h := congrArg ν (Subtype.ext h)
  negativeChamber := P.outerExponent_negative ν
  fullExponent := sameSplitParameter (P.fullSplit_eq ν).symm ν
  fullExponentRestriction H X h := congrArg ν (Subtype.ext h)

end Langlands.RealReductive.ParabolicPair
