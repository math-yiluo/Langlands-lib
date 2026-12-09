import Langlands.Cohomology.ArtinComparison.ComplexAnalyticOpenCohomology
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.CoherentWeakSerre
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-! # Coherence under restriction to an analytic open -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Topology

namespace Langlands.Cohomology.ArtinComparison

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option autoImplicit false

section OpenRestriction

variable {X : TopCat.{u}} (U : Opens X)

local notation "J" => Opens.grothendieckTopology X
local notation "K" => Opens.grothendieckTopology (TopCat.of U)
local notation "k" => U.isOpenEmbedding.functor

private local instance imageIsContinuous : (k).IsContinuous K J :=
  U.isOpenEmbedding.functor_isContinuous

private local instance imageIsCocontinuous : (k).IsCocontinuous K J :=
  (U.isOpenEmbedding.isOpenMap.adjunction.isCocontinuous_iff_coverPreserving K J).2
    (coverPreserving_opens_map U.inclusion')

private local instance imageOverIsEquivalence (V : Opens (TopCat.of U)) :
    (Over.post (X := V) k).IsEquivalence := by
  refine { full := ⟨?_⟩, essSurj := ⟨fun W => ?_⟩ }
  · intro A B f
    have h := ((Opens.map U.inclusion').map f.left).le
    change (Opens.map U.inclusion').obj ((k).obj A.left) ≤
      (Opens.map U.inclusion').obj ((k).obj B.left) at h
    simp only [Opens.map_functor_eq] at h
    exact ⟨Over.homMk (homOfLE h), Subsingleton.elim _ _⟩
  · have hWU : W.left ≤ U := fun x hx => by
      obtain ⟨y, _, rfl⟩ := W.hom.le hx
      exact y.2
    let W' := (Opens.map U.inclusion').obj W.left
    let i : W' ⟶ V := homOfLE fun x hx => by
      have hx' := ((Opens.map U.inclusion').map W.hom).le hx
      simpa only [Opens.map_functor_eq] using hx'
    exact ⟨Over.mk i, ⟨Over.isoMk (eqToIso
      ((Opens.functor_map_eq_inf U W.left).trans (inf_eq_left.mpr hWU)))⟩⟩

private local instance imageOverIsContinuous (V : Opens (TopCat.of U)) :
    (Over.post (X := V) k).IsContinuous ((K).over V) ((J).over ((k).obj V)) := by
  let := imageOverIsEquivalence U V
  let := imageIsContinuous U
  exact (Functor.isContinuous_iff_coverPreserving).2
    ((CoverPreserving.of_isContinuous k K J).overPost V)

private theorem imageOverIsCocontinuous (V : Opens (TopCat.of U)) :
    (Over.post (X := V) k).IsCocontinuous ((K).over V) ((J).over ((k).obj V)) := by
  have := imageIsCocontinuous U
  infer_instance

variable (R : X.Sheaf RingCat.{u})

private def restrictModule :
    SheafOfModules.{u} R ⥤ SheafOfModules.{u} (U.sheafRestrict.obj R) := by
  let F : Opens (TopCat.of U) ⥤ Opens X := k
  letI : F.IsContinuous K J := imageIsContinuous U
  exact SheafOfModules.pushforward (F := F) (R := R) (S := U.sheafRestrict.obj R) (𝟙 _)

private def imageSliceModule (V : Opens (TopCat.of U)) :
    SheafOfModules.{u} (R.over ((k).obj V)) ⥤
      SheafOfModules.{u} ((U.sheafRestrict.obj R).over V) := by
  let D := Over.post (X := V) k
  letI : D.IsContinuous ((K).over V) ((J).over ((k).obj V)) := imageOverIsContinuous U V
  exact SheafOfModules.pushforward (F := D) (R := R.over ((k).obj V))
    (S := (U.sheafRestrict.obj R).over V) (𝟙 _)

set_option maxHeartbeats 600000 in
private def restrictModuleOverIso (V : Opens (TopCat.of U)) :
    restrictModule U R ⋙ SheafOfModules.overFunctor (U.sheafRestrict.obj R) V ≅
      SheafOfModules.overFunctor R ((k).obj V) ⋙ imageSliceModule U R V := by
  let F : Opens (TopCat.of U) ⥤ Opens X := k
  letI : F.IsContinuous K J := imageIsContinuous U
  let D := Over.post (X := V) F
  letI : D.IsContinuous ((K).over V) ((J).over (F.obj V)) := imageOverIsContinuous U V
  letI : (Over.forget V ⋙ F).IsContinuous ((K).over V) J :=
    Functor.isContinuous_comp _ F _ K _
  letI : (D ⋙ Over.forget (F.obj V)).IsContinuous ((K).over V) J :=
    Functor.isContinuous_comp D _ _ ((J).over (F.obj V)) _
  exact (SheafOfModules.pushforwardComp (F := Over.forget V) (G := F) (𝟙 _) (𝟙 _)) ≪≫
    (SheafOfModules.pushforwardComp (F := D) (G := Over.forget (F.obj V)) (𝟙 _) (𝟙 _)).symm

private theorem restrictModule_isFiniteType {M : SheafOfModules.{u} R} [M.IsFiniteType] :
    ((restrictModule U R).obj M).IsFiniteType := by
  let φ : U.sheafRestrict.obj R ⟶ ((k).sheafPushforwardContinuous RingCat K J).obj R := 𝟙 _
  have (V : Opens (TopCat.of U)) :
      (Over.post (X := V) k).IsContinuous ((K).over V) ((J).over ((k).obj V)) :=
    imageOverIsContinuous U V
  have h (V : Opens (TopCat.of U)) (W : Opens X) (f : (k).obj V ⟶ W) :
      PreservesColimitsOfSize.{u, u} <|
        SheafOfModules.pushforward.{u} (R := R.over W)
          (F := Over.post (X := V) k ⋙ Over.map f)
          (((Over.forget V).sheafPushforwardContinuous RingCat ((K).over V) K).map φ) := by
    let G := Over.post (X := V) k ⋙ Over.map f
    have := imageOverIsCocontinuous U V
    have : G.IsCocontinuous ((K).over V) ((J).over W) :=
      isCocontinuous_comp _ _ _ ((J).over ((k).obj V))
    have : G.IsLeftAdjoint := by dsimp [G]; infer_instance
    let a : (U.sheafRestrict.obj R).over V ⟶
        (G.sheafPushforwardContinuous RingCat ((K).over V) ((J).over W)).obj (R.over W) :=
      ((Over.forget V).sheafPushforwardContinuous RingCat ((K).over V) K).map φ
    have : IsIso a := by dsimp [a, φ]; infer_instance
    change PreservesColimitsOfSize.{u, u} (SheafOfModules.pushforward a)
    infer_instance
  obtain ⟨P, hP⟩ := SheafOfModules.IsFiniteType.exists_localGeneratorsData M
  have := hP
  let Q := Stacks.SheafOfModules.localGeneratorsDataPushforward k φ (Iso.refl _) h P
  have hQ : Q.IsFiniteType :=
    Stacks.SheafOfModules.localGeneratorsDataPushforward_isFiniteType k φ (Iso.refl _) h P
  have hQ' : Q.shrink.IsFiniteType := by
    constructor
    intro i
    exact hQ.isFiniteType i.2.choose
  exact SheafOfModules.IsFiniteType.mk.{u, u, u} ⟨Q.shrink, hQ'⟩

private theorem restrictModule_isCoherent {M : SheafOfModules.{u} R}
    (hM : Stacks.SheafOfModules.IsCoherent (X := X) M) :
    Stacks.SheafOfModules.IsCoherent (X := TopCat.of U) ((restrictModule U R).obj M) := by
  have := hM
  refine ⟨restrictModule_isFiniteType U R, ?_⟩
  intro V I hI f
  let D := Over.post (X := V) k
  let e := D.asEquivalence
  have : e.functor.IsContinuous ((K).over V) ((J).over ((k).obj V)) :=
    imageOverIsContinuous U V
  have : e.functor.IsCocontinuous ((K).over V) ((J).over ((k).obj V)) :=
    imageOverIsCocontinuous U V
  have : e.inverse.IsContinuous ((J).over ((k).obj V)) ((K).over V) :=
    e.toAdjunction.isContinuous_of_isCocontinuous _ _
  let P := imageSliceModule U R V
  have : P.IsEquivalence := SheafOfModules.isEquivalence_pushforward_of_isIso e (𝟙 _)
  let a := (restrictModuleOverIso U R V).app M
  let b := SheafOfModules.mapFreeIso P I (Iso.refl _)
  let g := P.preimage (b.inv ≫ f ≫ a.hom)
  have hg : b.hom ≫ P.map g = f ≫ a.hom := by simp [g]
  have := hM.kernel_isFiniteType ((k).obj V) I hI g
  have : D.IsCocontinuous ((K).over V) ((J).over ((k).obj V)) :=
    imageOverIsCocontinuous U V
  have : (P.obj (kernel g)).IsFiniteType :=
    Stacks.SheafOfModules.isFiniteType_pushforward D (𝟙 _) (Iso.refl _)
  exact Stacks.SheafOfModules.isFiniteType_of_iso.{u} (M := P.obj (kernel g)) (N := kernel f)
    (PreservesKernel.iso P g ≪≫ (kernelIsIsoComp b.hom (P.map g)).symm ≪≫
      kernelIsoOfEq hg ≪≫ kernelCompMono f a.hom)

end OpenRestriction

/-- Restriction to an analytic open preserves coherence of holomorphic modules. -/
def ComplexAnalyticModuleRestrictCoherentStatement : Prop :=
  ∀ (Y : Over (Spec (.of ℂ))) (U : Opens (complexPoints Y))
    (F : SheafOfModules.{0} (complexHolomorphicRings Y)),
    Stacks.SheafOfModules.IsCoherent F →
      Stacks.SheafOfModules.IsCoherent ((complexAnalyticModuleRestrict Y U).obj F)

theorem complexAnalyticModuleRestrict_isCoherent :
    ComplexAnalyticModuleRestrictCoherentStatement := by
  intro Y U F hF
  exact restrictModule_isCoherent U (complexHolomorphicRings Y) hF

end Langlands.Cohomology.ArtinComparison
