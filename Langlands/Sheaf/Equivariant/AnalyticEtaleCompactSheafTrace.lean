import Langlands.Geometry.Analytic.EtaleSiteRestrictionCoherence
import Langlands.Sheaf.Equivariant.AnalyticEtaleProperRestriction

/-! # Compactly supported sections and analytic étale sheaf traces -/

noncomputable section

universe u v w

namespace Langlands.Sheaf.Equivariant.Analytic

open _root_.CategoryTheory _root_.CategoryTheory.Limits Opposite Set TopologicalSpace
open Langlands.Analytic.SaturatedAtlasPresentation
open Langlands.Sheaf.PointSupport

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option autoImplicit false

variable {K : Type u} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {V X : LocalizedCategory.{u, v, v} (K := K)} (f : V ⟶ X)
  (R : Type (max u (v + 1) w)) [CommRing R]

private abbrev moduleCoefficients (S : Type w) [CommRing S] := ModuleCat.{w} S
local notation "Modules" => moduleCoefficients R
local notation "SheafOn" T => Sheaf (etaleTopology T) Modules
local notation "dir" => EtaleSite.baseChangeDirectImage f Modules

private def baseChangeToSelf (U : EtaleSite X) : (EtaleSite.baseChange f).obj U ⟶ etaleSelf V :=
  etaleSelfIsTerminal.from _

/-- A section over the source gives a section of its direct image over the target,
using the canonical pullback of the identity étale test. -/
def etaleDirectImageSections :
    etaleSections.{u, v, w} V R ⟶ dir ⋙ etaleSections.{u, v, w} X R where
  app F := F.obj.map (baseChangeToSelf f (etaleSelf X)).op
  naturality _ _ a := (a.hom.naturality (baseChangeToSelf f (etaleSelf X)).op).symm

variable (Lᵥ Lₓ : Type w) [NormedField Lᵥ] [NormedAlgebra K Lᵥ]
  [NormedField Lₓ] [NormedAlgebra K Lₓ]
  [T2Space (localizedSpaceFunctor.obj V)] [T2Space (localizedSpaceFunctor.obj X)]
  (hV : ∀ y : (localizedFieldPointFunctor Lᵥ).obj V, EtaleSite.PointAxioms Lᵥ y)
  (hX : ∀ x : (localizedFieldPointFunctor Lₓ).obj X, EtaleSite.PointAxioms Lₓ x)
  (surjV : Function.Surjective (pointProjection Lᵥ V))
  (surjX : Function.Surjective (pointProjection Lₓ X))

include surjV in
private theorem restriction_open_eq_zero (F : SheafOn V) (s : F.obj.obj (op (etaleSelf V)))
    (W : Opens (localizedSpaceFunctor.obj V))
    (hW : ∀ y ∈ W, y ∉ etaleUnderlyingSupport Lᵥ hV F.obj s) :
    F.obj.map (openEtaleToSelf V W).op s = 0 := by
  let F₀ := (etaleUnderlyingSheaf V Modules).obj F
  let t := (etaleUnderlyingGlobalIso V F).hom s
  rw [← etaleUnderlyingGlobalIso_restrict.{u, v, w} V F W s]
  change F₀.obj.map (homOfLE le_top : W ⟶ ⊤).op t = 0
  let sW := F₀.obj.map (homOfLE le_top : W ⟶ ⊤).op t
  let S : Sieve W := {
    arrows _ a := F₀.obj.map a.op sW = 0
    downward_closed := by
      intro U U' a ha b
      rw [op_comp, F₀.obj.map_comp, ModuleCat.comp_apply]
      change F₀.obj.map b.op (F₀.obj.map a.op sW) = 0
      rw [ha, map_zero] }
  have hS : S ∈ Opens.grothendieckTopology (localizedSpaceFunctor.obj V) W := by
    intro y hy
    have hn : y ∉ support (underlyingTopologyPoint.{u, v, w} V) F₀.obj t := by
      rw [support_etaleUnderlyingGlobalIso Lᵥ hV surjV F s]
      exact hW y hy
    obtain ⟨U, hyU, hz⟩ := (not_mem_support_underlyingTopologyPoint_iff F₀.obj t y).mp hn
    let a : W ⊓ U ⟶ W := homOfLE inf_le_left
    let b : W ⊓ U ⟶ U := homOfLE inf_le_right
    refine ⟨W ⊓ U, a, ?_, hy, hyU⟩
    change F₀.obj.map a.op (F₀.obj.map (homOfLE le_top : W ⟶ ⊤).op t) = 0
    rw [← ModuleCat.comp_apply, ← F₀.obj.map_comp, ← op_comp,
      Subsingleton.elim (a ≫ (homOfLE le_top : W ⟶ ⊤)) (b ≫ (homOfLE le_top : U ⟶ ⊤)),
      op_comp, F₀.obj.map_comp, ModuleCat.comp_apply, hz, map_zero]
  exact isSeparated_of_isSheaf F₀.property hS (fun _ a ha => by
    change F₀.obj.map a.op sW = F₀.obj.map a.op 0
    rw [map_zero]
    exact ha)

include surjV surjX in
/-- If a closed set on the target contains the image of the support of a section,
it contains the support of the section of the direct image. -/
theorem etaleDirectImageSections_support_subset_of_isClosed (F : SheafOn V)
    (s : F.obj.obj (op (etaleSelf V))) {D : Set (localizedSpaceFunctor.obj X)} (hD : IsClosed D)
    (hS : localizedSpaceFunctor.map f '' etaleUnderlyingSupport Lᵥ hV F.obj s ⊆ D) :
    etaleUnderlyingSupport Lₓ hX ((dir).obj F).obj ((etaleDirectImageSections f R).app F s) ⊆ D := by
  let p := localizedSpaceFunctor.map f
  let W : Opens (localizedSpaceFunctor.obj X) := ⟨Dᶜ, hD.isOpen_compl⟩
  let Wᵥ := (Opens.map p).obj W
  let U := openEtaleObject X W
  let B := (EtaleSite.baseChange f).obj U
  have hB (b : localizedSpaceFunctor.obj B.left) : localizedSpaceFunctor.map B.hom b ∈ Wᵥ := by
    have w := congrArg (fun g : B.left ⟶ X => localizedSpaceFunctor.map g b)
      (EtaleSite.baseChange_isPullback f U).w
    simp only [Functor.map_comp, TopCat.comp_app] at w
    change _ = p (localizedSpaceFunctor.map B.hom b) at w
    change p (localizedSpaceFunctor.map B.hom b) ∈ W
    rw [← w]
    exact mem_open_of_openEtale_hom X (𝟙 U)
      (localizedSpaceFunctor.map (EtaleSite.baseChangeProjection f U) b)
  let b := openEtaleLift V Wᵥ B hB
  have hz : F.obj.map (openEtaleToSelf V Wᵥ).op s = 0 :=
    restriction_open_eq_zero R Lᵥ hV surjV F s Wᵥ (fun y hy hys => hy (hS ⟨y, hys, rfl⟩))
  have hzero : ((dir).obj F).obj.map (openEtaleToSelf X W).op
      ((etaleDirectImageSections f R).app F s) = 0 := by
    let a := (EtaleSite.baseChange f).map (openEtaleToSelf X W)
    have he : a ≫ baseChangeToSelf f (etaleSelf X) = b ≫ openEtaleToSelf V Wᵥ :=
      etaleSelfIsTerminal.hom_ext _ _
    change F.obj.map a.op (F.obj.map (baseChangeToSelf f (etaleSelf X)).op s) = 0
    rw [← ModuleCat.comp_apply, ← F.obj.map_comp, ← op_comp, he, op_comp, F.obj.map_comp,
      ModuleCat.comp_apply, hz, map_zero]
  intro x hx
  by_contra hxc
  have hxU : x ∈ Set.range (localizedSpaceFunctor.map U.hom) :=
    ⟨⟨x, hxc⟩, domainι_apply _ _⟩
  exact ((not_mem_etaleUnderlyingSupport_iff Lₓ hX
    (etalePointLifting_of_hausdorff Lₓ hX) surjX _ _ x).2
      ⟨U, openEtaleToSelf X W, hxU, hzero⟩) hx

include surjV surjX in
private theorem directImage_isCompactlySupported (F : SheafOn V)
    (s : (etaleCompactSections Lᵥ hV R).obj F) :
    letI := pointTopology Lₓ X
    IsCompactlySupported (etalePoints Lₓ hX) ((dir).obj F).obj
      ((etaleDirectImageSections f R).app F s.val) := by
  let := pointTopology Lₓ X
  obtain ⟨A, hA, hs⟩ := (exists_isCompact_superset_iff_of_surjective Lᵥ surjV _).mp s.property
  have hC := hA.image (localizedSpaceFunctor.map f).hom.continuous
  refine (exists_isCompact_superset_iff_of_surjective Lₓ surjX _).2 ⟨_, hC, ?_⟩
  exact etaleDirectImageSections_support_subset_of_isClosed f R Lᵥ Lₓ hV hX surjV surjX F
    s.val hC.isClosed (Set.image_mono hs)

/-- Compactly supported sections of a source sheaf give compactly supported
sections of its direct image, with support bounded by the image of a compact bound. -/
def etaleDirectImageCompactSections :
    etaleCompactSections Lᵥ hV R ⟶ dir ⋙ etaleCompactSections Lₓ hX R where
  app F := ModuleCat.ofHom (((etaleDirectImageSections f R).app F).hom.restrict
    (fun s hs => directImage_isCompactlySupported f R Lᵥ Lₓ hV hX surjV surjX F ⟨s, hs⟩))
  naturality F G a := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro s
    apply Subtype.ext
    exact ConcreteCategory.congr_hom ((etaleDirectImageSections f R).naturality a) s.val

variable (hf : etale f)
local notation "res" => EtaleSite.restriction Modules hf

/-- A trace from the direct image of restricted coefficients to the original sheaf
induces a trace on compactly supported sections. -/
def etaleCompactSectionsSheafTrace (τ : res ⋙ dir ⟶ 𝟭 (SheafOn X)) :
    res ⋙ etaleCompactSections Lᵥ hV R ⟶ etaleCompactSections Lₓ hX R :=
  Functor.whiskerLeft res (etaleDirectImageCompactSections f R Lᵥ Lₓ hV hX surjV surjX) ≫
    (Functor.associator _ _ _).inv ≫ Functor.whiskerRight τ _ ≫ (Functor.leftUnitor _).hom

/-- A degree formula for the sheaf trace also holds on compactly supported sections. -/
theorem etaleCompactSectionsRestriction_sheafTrace
    (hp : IsProperMap (localizedSpaceFunctor.map f)) (τ : res ⋙ dir ⟶ 𝟭 (SheafOn X))
    (n : ℕ) (hτ : ∀ F : SheafOn X,
      (EtaleSite.postcomposeEtaleAdjunction f Modules hf).unit.app F ≫ τ.app F = n • 𝟙 F) :
    etaleCompactSectionsRestriction.{u, v, w} hf R Lᵥ Lₓ hV hX surjV surjX hp ≫
      etaleCompactSectionsSheafTrace f R Lᵥ Lₓ hV hX surjV surjX hf τ =
        n • 𝟙 (etaleCompactSections Lₓ hX R) := by
  apply NatTrans.ext
  funext F
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro s
  apply Subtype.ext
  let a : (EtaleSite.postcomposeEtale hf).obj (etaleSelf V) ⟶ etaleSelf X :=
    etaleSelfIsTerminal.from _
  let b := (EtaleSite.postcomposeEtale hf).map (baseChangeToSelf f (etaleSelf X))
  change (τ.app F).hom.app (op (etaleSelf X)) (F.obj.map b.op (F.obj.map a.op s.val)) =
    n • s.val
  let hproj : (EtaleSite.baseChange f ⋙ EtaleSite.postcomposeEtale hf).obj (etaleSelf X) ⟶
      etaleSelf X := MorphismProperty.Over.homMk (EtaleSite.baseChangeProjection f (etaleSelf X))
        (EtaleSite.baseChange_isPullback f (etaleSelf X)).w
  have he : b ≫ a = hproj := etaleSelfIsTerminal.hom_ext _ _
  rw [← ModuleCat.comp_apply, ← F.obj.map_comp, ← op_comp, he]
  have h := congrArg (fun m => (etaleSections.{u, v, w} X R).map m) (hτ F)
  rw [Functor.map_comp, Functor.map_nsmul, (etaleSections.{u, v, w} X R).map_id F] at h
  change F.obj.map hproj.op ≫ (τ.app F).hom.app (op (etaleSelf X)) =
    n • 𝟙 (F.obj.obj (op (etaleSelf X))) at h
  calc
    _ = (n • 𝟙 (F.obj.obj (op (etaleSelf X)))) s.val := ConcreteCategory.congr_hom h s.val
    _ = _ := by
      change (n • (LinearMap.id : F.obj.obj (op (etaleSelf X)) →ₗ[R] _)) s.val = _
      simp

end Langlands.Sheaf.Equivariant.Analytic
