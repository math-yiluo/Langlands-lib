import Langlands.Representation.RealReductive.VoganFiniteCenterProjection
import Langlands.Representation.RealReductive.VoganNilDeterminantShift

/-! # The joint Levi eigenspace on untwisted nilradical homology -/
noncomputable section
set_option autoImplicit false
namespace Langlands.RealReductive
open Langlands.Archimedean HarishChandraPair ModuleRep ModuleCochainComplex
open Langlands.Automorphic UniversalEnvelopingAlgebra
open private isGKModule_restrict from
  Langlands.Representation.RealReductive.InfinitesimalCharacterFiniteLengthReductionProof
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v w z
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}

namespace RealReductiveGroup
variable (X : ModuleRep.{v,u,w} R.harishChandraPair) (ψ : R.envelopingCenter →ₐ[ℂ] ℂ)

/-- The simultaneous eigenspace for the specified infinitesimal character. -/
def infinitesimalEigenspace : Submodule ℂ X.Space where
  carrier := {x | ∀ a : R.envelopingCenter, lift ℂ X.lieAction a.val x = ψ a • x}
  zero_mem' a := by rw [map_zero,smul_zero]
  add_mem' {x y} hx hy a := by rw [map_add,hx a,hy a,smul_add]
  smul_mem' c x hx a := by rw [map_smul,hx a,smul_comm]

variable (hR : R.IsInnerType)
include hR in
theorem infinitesimalEigenspace_stable :
    PlaceComponent.IsStable X.groupAction X.lieAction (infinitesimalEigenspace X ψ) := by
  have hc := center_intertwines_of_restricted_adjoint X hR id (fun _ _ => rfl)
  constructor
  · intro k x hx a
    rw [(hc a).1 k x,hx a,map_smul]
    rfl
  · intro Y x hx a
    rw [(hc a).2 Y x,hx a,map_smul]
    rfl

/-- The joint eigenspace as a pair module for an inner-type group. -/
def infinitesimalSubmodule (hR : R.IsInnerType) : ModuleRep.{v,u,w} R.harishChandraPair where
  Space := infinitesimalEigenspace X ψ
  groupAction := PlaceComponent.restrictCompact (infinitesimalEigenspace_stable X ψ hR)
  lieAction := PlaceComponent.restrictLie (infinitesimalEigenspace_stable X ψ hR)
  isGKModule := isGKModule_restrict _ (infinitesimalEigenspace_stable X ψ hR) X.isGKModule

include hR
theorem infinitesimalSubmodule_inclusion :
    (infinitesimalSubmodule X ψ hR).Intertwines X (infinitesimalEigenspace X ψ).subtype :=
  ⟨fun _ _ => rfl,fun _ _ => rfl⟩

theorem infinitesimalSubmodule_character :
    HasSpecifiedInfinitesimalCharacter R (infinitesimalSubmodule X ψ hR).lieAction ψ := by
  intro a
  apply LinearMap.ext
  intro x
  apply (infinitesimalEigenspace X ψ).injective_subtype
  exact (VoganLieResolution.intertwines_lift _ _ _
    (infinitesimalSubmodule_inclusion X ψ hR).2 a.val x).trans (x.prop a)

end RealReductiveGroup

namespace VoganThetaParabolic
open RealReductiveGroup
variable (Q : VoganThetaParabolic R)
variable (X : ModuleRep.{v,u,max u w} R.harishChandraPair)
  (hR : R.IsInnerType) (ψ : R.envelopingCenter →ₐ[ℂ] ℂ)
  (hX : HasSpecifiedInfinitesimalCharacter R X.lieAction ψ)
include hR hX
variable {n : ℕ} {Y : ModuleRep.{v,u,z} R.harishChandraPair}
  {W : ModuleRep.{v,u,max u w} Q.levi.group.harishChandraPair}
  {I : ModuleCochainComplex.{v,u,max u w} Q.parabolicPair}
  {J : ModuleCochainComplex.{v,u,max u w} R.harishChandraPair}

/-- A nonzero arrow into the first derived value detects the inducing
character on an untwisted lower homology submodule or gives an arrow
from homology in the same degree to the twisted input. -/
theorem first_nilHomology_submodule (hi : I.IsInjectiveResolution (Q.standardInput W))
    (hj : I.IsRightAdjointComplex Q.standardMap J) (hy : J.IsCohomology n Y)
    (he : ∀ m < n, J.IsExactAt m) (f : X.arrows Y) (hf : f ≠ 0)
    (χ : Q.levi.group.envelopingCenter →ₐ[ℂ] ℂ)
    (hχ : HasSpecifiedInfinitesimalCharacter Q.levi.group W.lieAction χ) :
    (∃ m < n, ∃ V : ModuleRep.{v,u,max u w} Q.levi.group.harishChandraPair,
      Nontrivial V.Space ∧ HasSpecifiedInfinitesimalCharacter Q.levi.group V.lieAction χ ∧
      ∃ j : V.arrows (Q.untwistedLevi (Q.nilHomology X m)), Function.Injective j.val) ∨
    ∃ g : (Q.nilHomology X n).arrows (Q.standardInput W), g ≠ 0 := by
  refine Or.imp_left ?_ (Q.first_nilHomology_alternative X hR ψ hX hi hj hy he f hf
    (Q.inputCharacter χ) (standardInput_character hχ))
  rintro ⟨m,hm,x,hx,h⟩
  let T := Q.untwistedLevi (Q.nilHomology X m)
  have hl := Q.levi_isInnerType hR
  refine ⟨m,hm,infinitesimalSubmodule T χ hl,?_,infinitesimalSubmodule_character T χ hl,
    ⟨_,infinitesimalSubmodule_inclusion T χ hl⟩,(infinitesimalEigenspace T χ).injective_subtype⟩
  have hm' : x ∈ infinitesimalEigenspace T χ := Q.untwistedLevi_eigenvector _ x h
  exact ⟨⟨⟨x,hm'⟩,0,fun e => hx (congrArg Subtype.val e)⟩⟩

end VoganThetaParabolic
end Langlands.RealReductive
