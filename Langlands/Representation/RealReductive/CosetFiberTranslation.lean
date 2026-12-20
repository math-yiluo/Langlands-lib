import Langlands.Representation.RealReductive.FiniteIndexCosetProjection

/-! # Translation of a coset fiber by restriction to the identity component -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Langlands.Archimedean Langlands.Algebra Langlands.LinearLieGroup
open scoped Classical TensorProduct
namespace Langlands.RealReductive.GKModule
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
universe u v w i j t
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G}
local notation "D" => R.identityComponent
local notation "E" => LieEnvelopingEquiv.complex R.lieEquivToIdentityComponent
local notation "ιK" => R.identityCompactInclusion

private theorem component_pairAdjoint (k : (D).maximalCompact) (Z : (D).complexLieAlgebra) :
    (E).symm ((D).harishChandraPair.ad k Z) = R.harishChandraPair.ad (ιK k) ((E).symm Z) := by
  obtain ⟨X,rfl⟩ := (E).surjective Z
  apply (E).injective
  change E ((E).symm ((D).harishChandraPair.ad k (E X))) = E (R.harishChandraPair.ad (ιK k) ((E).symm (E X)))
  rw [LieEquiv.apply_symm_apply, LieEquiv.symm_apply_apply]
  induction X using TensorProduct.inductionOn with
  | tmul z X =>
    rw [LieEnvelopingEquiv.complex_tmul, RealReductiveGroup.harishChandraPair_ad,
      RealReductiveGroup.harishChandraPair_ad, RealReductiveGroup.pairAdjoint_tmul,
      RealReductiveGroup.pairAdjoint_tmul, LieEnvelopingEquiv.complex_tmul]
    exact congrArg (fun Y : (D).lieAlgebra => z ⊗ₜ[ℝ] Y) (Subtype.ext rfl)
  | add X Y hX hY => simp only [map_add,hX,hY]

/-- Restrict the compact action and use the canonical Lie algebra identification. -/
abbrev restrictComponent (F : GKModule.{u,v,j} R) : GKModule.{u,v,j} (D) where
  Space := F.Space
  compactAction := F.compactAction.comp ιK
  lieAction := F.lieAction.comp (E).symm.toLieHom
  compatible := by
    refine ⟨?_,fun x l => (F.compatible.2.1 x l).comp R.continuous_identityCompactInclusion,?_,?_⟩
    · intro x
      have : FiniteDimensional ℂ (FiniteVectors.orbitSpan F.compactAction x) := F.compatible.1 x
      refine Submodule.finiteDimensional_of_le (S₂ := FiniteVectors.orbitSpan F.compactAction x)
        (Submodule.span_le.mpr ?_)
      rintro _ ⟨k,rfl⟩
      exact FiniteVectors.action_mem_orbitSpan _ (ιK k) _
    · rintro γ _ ⟨hγ,Y,rfl,hY⟩
      obtain ⟨X,rfl⟩ := R.lieEquivToIdentityComponent.surjective Y
      have ht : R.harishChandraPair.IsTangent (fun t => ιK (γ t)) ((1 : ℂ) ⊗ₜ[ℝ] X) :=
        ⟨by simp only [hγ,map_one], X, rfl, hY⟩
      intro x l
      change HasDerivAt (fun t => l (F.compactAction (ιK (γ t)) x)) (l (F.lieAction ((E).symm ((E) ((1 : ℂ) ⊗ₜ[ℝ] X))) x)) _
      rw [LieEquiv.symm_apply_apply]
      exact F.compatible.2.2.1 _ _ ht x l
    · intro k Z x
      change F.compactAction (ιK k) (F.lieAction ((E).symm Z) x) =
        F.lieAction ((E).symm ((D).harishChandraPair.ad k Z)) (F.compactAction (ιK k) x)
      rw [component_pairAdjoint, F.compatible.2.2.2]

theorem restrictComponent_lie (F : GKModule.{u,v,j} R) (Z : R.complexLieAlgebra) :
    F.restrictComponent.lieAction (E Z) = F.lieAction Z := by
  change F.lieAction ((E).symm (E Z)) = _
  rw [LieEquiv.symm_apply_apply]

variable {I : Type t} [Group I] [Fintype I] {p : R.maximalCompact →* I} {s : I → R.maximalCompact}
  {X : GKModule.{u,v,w} R} {Y : GKModule.{u,v,i} R.identityComponent}

namespace CosetFiber

/-- Tensor the fiber with the restriction of the full tensor factor. -/
def tensor (C : X.CosetFiber Y p s) (F : GKModule.{u,v,j} R) :
    (X.tensor F).CosetFiber (Y.tensor F.restrictComponent) p s where
  incl := C.incl.rTensor F.Space
  proj := C.proj.rTensor F.Space
  left_inv := by
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul x y => simp only [LinearMap.rTensor_tmul, C.left_inv]
    | add x y h₁ h₂ => simp only [map_add, h₁, h₂]
  incl_lie := by
    intro Z x
    induction x using TensorProduct.inductionOn with
    | tmul x y => simp only [GKModule.tensor,tensorLieAction_tmul, LinearMap.rTensor_tmul,
        map_add, C.incl_lie, LieHom.comp_apply, LieEquiv.coe_toLieHom, LieEquiv.symm_apply_apply]
    | add x y h₁ h₂ => simp only [map_add, h₁, h₂]
  proj_lie := by
    intro Z x
    induction x using TensorProduct.inductionOn with
    | tmul x y => simp only [GKModule.tensor,tensorLieAction_tmul, LinearMap.rTensor_tmul,
        map_add, C.proj_lie, LieHom.comp_apply, LieEquiv.coe_toLieHom, LieEquiv.symm_apply_apply]
    | add x y h₁ h₂ => simp only [map_add, h₁, h₂]
  incl_compact := by
    intro k x
    induction x using TensorProduct.inductionOn with
    | tmul x y => simp only [GKModule.tensor,tensorKRepresentation_tmul, LinearMap.rTensor_tmul,
        C.incl_compact]; rfl
    | add x y h₁ h₂ => simp only [map_add, h₁, h₂]
  proj_compact := by
    intro k x
    induction x using TensorProduct.inductionOn with
    | tmul x y => simp only [GKModule.tensor,tensorKRepresentation_tmul, LinearMap.rTensor_tmul,
        C.proj_compact]; rfl
    | add x y h₁ h₂ => simp only [map_add, h₁, h₂]
  isProjection := by
    rw [← LinearMap.rTensor_comp]
    exact C.isProjection.rTensor F

local notation "Zmap" => LieEnvelopingEquiv.center (LieEnvelopingEquiv.enveloping E)

theorem component_generalizedEigenspace (χ : (D).envelopingCenter → ℂ) :
    generalizedEigenspace (Y.lieAction.comp (E).toLieHom) (χ ∘ Zmap) =
      generalizedEigenspace Y.lieAction χ := by
  ext x
  rw [mem_generalizedEigenspace, mem_generalizedEigenspace]
  simp only [lift_comp_apply, Function.comp_apply]
  constructor
  · intro h z
    obtain ⟨a, rfl⟩ := (Zmap).surjective z
    exact h a
  · exact fun h a => h (Zmap a)

/-- Take the corresponding generalized central blocks on the two sides. -/
def block (C : X.CosetFiber Y p s) (χ : (D).envelopingCenter → ℂ)
    (hR : R.IsInnerType) (hD : (D).IsInnerType) :
    (X.generalizedCentralBlock (χ ∘ Zmap) hR).CosetFiber (Y.generalizedCentralBlock χ hD) p s where
  incl := (C.incl.domRestrict _).codRestrict _ (fun x => by
    have hx := (component_generalizedEigenspace (Y := Y) χ).ge x.property
    exact mapsTo_generalizedEigenspace_of_center_intertwines (dV := Y.lieAction.comp (E).toLieHom)
      (dW := X.lieAction) (χ ∘ Zmap) C.incl
      (fun z => lift_apply_map_of_intertwines _ _ C.incl C.incl_lie z.val) hx)
  proj := (C.proj.domRestrict _).codRestrict _ (fun x => by
    change C.proj x.val ∈ generalizedEigenspace Y.lieAction χ
    rw [← component_generalizedEigenspace (Y := Y)]
    exact mapsTo_generalizedEigenspace_of_center_intertwines (dV := X.lieAction)
      (dW := Y.lieAction.comp (E).toLieHom) (χ ∘ Zmap) C.proj
      (fun z => lift_apply_map_of_intertwines _ _ C.proj C.proj_lie z.val) x.property)
  left_inv := fun x => Subtype.ext (C.left_inv x.val)
  incl_lie := fun Z x => Subtype.ext (C.incl_lie Z x.val)
  proj_lie := fun Z x => Subtype.ext (C.proj_lie Z x.val)
  incl_compact := fun k x => Subtype.ext (C.incl_compact k x.val)
  proj_compact := fun k x => Subtype.ext (C.proj_compact k x.val)
  isProjection := C.isProjection.block (χ ∘ Zmap) hR

/-- The distinguished fiber of a translation is the translation of the original
fiber by the restricted factor and corresponding central character. -/
def translation (C : X.CosetFiber Y p s) (F : GKModule.{u,v,j} R) (χ : (D).envelopingCenter →ₐ[ℂ] ℂ)
    (hR : R.IsInnerType) (hD : (D).IsInnerType) :
    (X.translation F (R.componentCharacterPullback χ) hR).CosetFiber
      (Y.translation F.restrictComponent χ hD) p s :=
  (C.tensor F).block χ hR hD

end CosetFiber
end Langlands.RealReductive.GKModule
