import Langlands.Representation.RealReductive.VoganCompactIntermediate
import Langlands.Representation.RealReductive.IndexRepresentation
import Langlands.Representation.RealReductive.KTypeDifferential
import Langlands.Representation.RealReductive.Vogan.PairModuleFiniteTensor
import Langlands.Representation.Archimedean.RelativeCohomologyTangent
import Langlands.Representation.Archimedean.GKModuleIndependentFamilyFinite
import Langlands.Representation.Archimedean.ExteriorPowerDerivation

/-! # The compact Levi module of exterior generators -/

noncomputable section
set_option autoImplicit false
open scoped TensorProduct
namespace Langlands.RealReductive.VoganThetaParabolic
open Langlands.Archimedean HarishChandraPair
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  (Q : VoganThetaParabolic R)
local notation "L" => Q.levi.group
local notation "B" => Q.levi.group.maximalCompact
local notation "j" => Q.levi.compactInclusion
local notation "D" => Q.compactIntermediatePair
local notation "S" => Q.compactIntermediatePair.kAlgebra.toSubmodule
local notation "T" => R.kAlgebra ⧸ Q.compactIntermediatePair.kAlgebra.toSubmodule

/-- The compact Levi Lie algebra acts on the compact tangent quotient. -/
def compactTangentLie : (L).kAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (T) :=
  quotientLieAction ((LieAlgebra.ad ℂ R.kAlgebra).comp Q.compactLieInclusion) (S)
    (fun X _ h => (D).kAlgebra.lie_mem (show Q.compactLieInclusion X ∈ (D).kAlgebra from ⟨X,rfl⟩) h)

theorem compactTangentLie_mk (Z : (L).kAlgebra) (x : R.kAlgebra) :
    Q.compactTangentLie Z ((S).mkQ x) = (S).mkQ ⁅Q.compactLieInclusion Z,x⁆ := rfl

theorem compactTangentLie_differential :
    (L).IsKTypeDifferential (D).tangentAction Q.compactTangentLie := by
  constructor
  · intro x l
    obtain ⟨y,rfl⟩ := (S).mkQ_surjective x
    obtain ⟨φ,hφ⟩ := LinearMap.exists_extend (p := R.kAlgebra.toSubmodule) (l.comp (S).mkQ)
    change Continuous fun k => (l.comp (S).mkQ) ((D).ad k y)
    rw [← hφ]
    exact (R.continuous_apply_complexAdjoint φ y.val).comp
      (continuous_subtype_val.comp Q.levi.continuous_compactInclusion)
  · intro γ Z hz x l
    obtain ⟨y,rfl⟩ := (S).mkQ_surjective x
    exact Q.compactIntermediate_compatible.hasDerivAt_ad γ (Q.compactLieInclusion Z)
      ⟨Z,rfl,hz⟩ y (l.comp (S).mkQ)

theorem compactExterior_differential (n : ℕ) :
    (L).IsKTypeDifferential ((D).tangentExteriorAction n)
      ((exteriorPowerLieHom n).comp Q.compactTangentLie) := by
  have hd := Q.compactTangentLie_differential
  constructor
  · intro x l
    have h := continuous_tensor_exteriorPower_coefficient n (D).tangentAction
      (fun _ => LinearMap.id (R := ℂ) (M := ℂ)) hd.1 (fun _ _ => continuous_const)
      (x ⊗ₜ[ℂ] (1 : ℂ)) (l.comp (TensorProduct.rid ℂ _).toLinearMap)
    change Continuous fun k => l (exteriorPower.map n ((D).tangentAction k) x)
    simpa only [TensorProduct.map_tmul,LinearMap.id_apply,LinearMap.comp_apply,
      LinearEquiv.coe_coe,TensorProduct.rid_tmul,one_smul] using h
  · intro γ Z hz x l
    have h0 : γ 0 = 1 := (L).harishChandraPair_isCompatible.tangent_zero γ Z.val hz
    exact hasDerivAt_exteriorPower_map n (fun t => (D).tangentAction (γ t))
      (Q.compactTangentLie Z) (by rw [h0,map_one]) (hd.2 γ Z hz) x l

/-- Exterior powers of the compact tangent quotient, as compact Levi pair modules. -/
def compactWedge (n : ℕ) : ModuleRep.{v,u,u} Q.levi.group.compactPair where
  Space := ⋀[ℂ]^n (T)
  groupAction := (D).tangentExteriorAction n
  lieAction := (exteriorPowerLieHom n).comp Q.compactTangentLie
  isGKModule := by
    have hd := Q.compactExterior_differential n
    refine ⟨fun x => ?_,hd.1,hd.2,fun k X x => hd.map_apply_conj k X x⟩
    unfold Langlands.FiniteVectors.IsFiniteVector
    infer_instance

/-- Restrict the given compact type along the compact Levi inclusion. -/
def restrictedType (τ : VoganCompactType.{u,v,0} R) : ModuleRep.{v,u,0} Q.levi.group.compactPair where
  Space := τ.module.Space
  groupAction := τ.module.groupAction.comp (j)
  lieAction := τ.module.lieAction.comp Q.compactLieInclusion
  isGKModule := by
    have : FiniteDimensional ℂ τ.module.Space := τ.finite
    refine ⟨fun _ => by unfold Langlands.FiniteVectors.IsFiniteVector; infer_instance,
      fun v l => (τ.module.isGKModule.2.1 v l).comp Q.levi.continuous_compactInclusion,
      fun γ X h => τ.module.isGKModule.2.2.1 _ _ (Q.compactIntermediate_tangent ⟨X,rfl,h⟩),?_⟩
    intro k X x
    change τ.module.groupAction (j k) (τ.module.lieAction (Q.compactLieInclusion X) x) =
      τ.module.lieAction (Q.compactLieInclusion ((L).compactPair.ad k X)) (τ.module.groupAction (j k) x)
    rw [Q.compactLieInclusion_ad,τ.module.isGKModule.2.2.2]

/-- Generators for the degree `n` term of the compact resolution. -/
abbrev compactGenerators (τ : VoganCompactType.{u,v,0} R) (n : ℕ) :=
  (Q.compactWedge n).tensorProduct (Q.restrictedType τ)
    (fun γ X h => (L).harishChandraPair_isCompatible.tangent_zero γ X.val h)

end Langlands.RealReductive.VoganThetaParabolic
