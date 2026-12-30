import Langlands.Representation.RealReductive.VoganChamberExponents
import Langlands.Representation.RealReductive.VoganWallChange

/-! # Cuspidal induction as the split-first polarization -/
noncomputable section
set_option autoImplicit false
open scoped TensorProduct
namespace Langlands.RealReductive.VoganCharacterData
open Langlands.Archimedean HarishChandraPair RealReductiveGroup
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v w z
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  (γ : VoganCharacterData R) (P : ParabolicPair R) (hp : P.splitPart = γ.cartan.ambientSplitLie)
local notation "C" => γ.cartan
local notation "S" => γ.splitFirst P hp
local notation "s" => γ.splitFirst_chamber P hp
local notation "B" => γ.chamberCut (s)
local notation "j" => P.zeroLeviRealization.complexInclusion

/-- Extend the Cartan weight of the split-first line from the chamber
subalgebra to the ambient space using a linear retraction. -/
def splitFirstFunctional : Module.Dual ℂ R.complexLieAlgebra :=
  (γ.polarizationWeight (S)).comp ((γ.cartanPart (s)).comp (B).lie.incl.toLinearMap.leftInverse)

local notation "F" => γ.splitFirstFunctional P hp

theorem splitFirstFunctional_apply (x : (B).lie) :
    (F) x.val = γ.polarizationWeight (S) (γ.cartanPart (s) x) := by
  change γ.polarizationWeight (S) (γ.cartanPart (s)
    ((B).lie.incl.toLinearMap.leftInverse ((B).lie.incl.toLinearMap x))) = _
  rw [LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr Subtype.val_injective)]

theorem splitFirstFunctional_cartan (X : (C).complexLie) :
    (F) X.val = γ.polarizationWeight (S) X :=
  (γ.splitFirstFunctional_apply P hp ((B).cartan X)).trans
    (congrArg _ (γ.cartanPart_cartan (s) X))

theorem splitFirstFunctional_nil {X : R.complexLieAlgebra} (hx : X ∈ (C).rootSum (S)) :
    (F) X = 0 := by
  let y : (B).lie := ⟨X,(C).rootSum_mono (Set.subset_insert 0 (S)) hx⟩
  exact (γ.splitFirstFunctional_apply P hp y).trans (by rw [γ.cartanPart_zero (s) y hx,map_zero])

set_option maxHeartbeats 700000 in
theorem splitFirstFunctional_parabolic {ν : P.ComplexDual} (hv : γ.HasSplitExponent P.splitPart ν)
    (X : P.complexParabolicLie) :
    (F) X.val = (F) ((j) (P.zeroProjectionLie X)) + P.normalizedShift ν X := by
  let f := (F).comp P.complexParabolicLie.incl.toLinearMap
  let g := (F).comp ((j).toLinearMap.comp P.zeroProjectionLie.toLinearMap) + P.normalizedShift ν
  let U := LinearMap.ker (f - g)
  have hu (Y : P.complexParabolicLie) : Y ∈ U ↔
      (F) Y.val = (F) ((j) (P.zeroProjectionLie Y)) + P.normalizedShift ν Y := by
    rw [show U = LinearMap.ker (f - g) from rfl,LinearMap.mem_ker,LinearMap.sub_apply,sub_eq_zero]
    rfl
  apply (hu X).mp
  refine P.complexParabolicLie_le_of_directions U ?_ ?_ ?_ X
  · intro Y
    rw [hu,P.zeroSection_val,P.zeroProjectionLie_inclusion,P.normalizedShift_inclusion,add_zero]
  · intro H
    erw [hu,P.zeroProjectionLie_split,map_zero (F),zero_add,P.normalizedShift_split]
    exact (γ.splitFirstFunctional_cartan P hp (γ.splitCartanVector P hp H)).trans
      (γ.splitFirst_weight_split P hp hv H)
  · intro Y hY
    erw [hu,P.zeroProjectionLie_nil,map_zero (F),zero_add,P.normalizedShift_nil]
    apply γ.splitFirstFunctional_nil P hp
    rw [γ.splitFirst_eq P hp,(C).rootSum_union,← γ.complexNilradical_eq P hp]
    exact Submodule.mem_sup_left (P.one_tmul_mem_complexNilradical (Y := Y) hY)

namespace CuspidalPresentation
variable {γ P} (D : CuspidalPresentation.{u,v,w} γ P)
local notation "L" => P.realSplitInduction.pullLie D.borel.standardMap
local notation "E" => D.cartanSource.lieEquiv (B) (D.cuspidalMap_range hp)

theorem splitFirstFunctional_borel (Y : D.borel.lie) :
    (F) ((j) Y.val) = D.compactInputWeight (D.cartanProjection Y) := by
  let Z := D.borel.leviToLie (D.borel.projection Y)
  have hn : Y - Z ∈ D.borel.nilradical := by
    change D.borel.projection (Y - D.borel.leviToLie (D.borel.projection Y)) = 0
    rw [map_sub,D.borel.projection_leviToLie,sub_self]
  have hz : (F) ((j) (Y - Z).val) = 0 := by
    apply γ.splitFirstFunctional_nil P hp
    rw [← D.cuspidalRadical_eq hp]
    exact Submodule.mem_sup_right ⟨_,⟨Y - Z,hn,rfl⟩,rfl⟩
  change (F) ((j) (Y.val - Z.val)) = 0 at hz
  erw [map_sub,map_sub,sub_eq_zero] at hz
  have he : (j) Z.val = (D.inclusion (D.cartanProjection Y)).val := (D.inclusion_eq (D.cartanProjection Y)).symm
  rw [hz,he,γ.splitFirstFunctional_cartan P hp,D.splitFirst_weight_inclusion hp]

variable {ν : P.ComplexDual} (hv : γ.HasSplitExponent P.splitPart ν)
include hv

theorem splitFirst_inputWeight (X : L) :
    D.inputWeight ν X = γ.polarizationWeight (S) (γ.cartanPart (s) ((E) X)) := by
  have he : P.zeroProjectionLie X.val.2 = X.val.1.val := X.property
  rw [D.inputWeight_apply,← γ.splitFirstFunctional_apply P hp,D.cartanSource.lieEquiv_val,
    P.cuspidalMap_val,γ.splitFirstFunctional_parabolic P hp hv,he,D.splitFirstFunctional_borel hp]

include D in
set_option maxHeartbeats 900000 in
theorem splitFirst_differential : γ.HasPolarizationDifferential (S) := by
  let V := P.cuspidalInput ν D.borel D.line
  let e := D.inputEquiv ν
  let x := e.symm 1
  have hx : e.toLinearMap x = 1 := e.apply_symm_apply 1
  let k := D.cartanSource.compact.equiv.symm
  have hk (t : (C).compactSubgroup) : e.toLinearMap (V.groupAction (k t) x) =
      (γ.polarizationCharacter (S) t : ℂ) := by
    have ht : D.compactCartanEquiv (k t) = t := D.cartanSource.compact.equiv.apply_symm_apply t
    unfold V
    rw [D.cuspidalInput_group,map_smul,hx,smul_eq_mul,mul_one,D.splitFirst_character hp,ht]
  constructor
  · have hc := (V.isGKModule.2.1 x e.toLinearMap).comp D.cartanSource.compact.continuous_symm
    exact hc.congr hk
  intro c H hH
  have ht : R.IsPairTangent (fun t => (P.cuspidalMap D.borel).groupHom (k (c t))) H.val := by
    have he : (fun t => (P.cuspidalMap D.borel).groupHom (k (c t))) = (C).toMaximalCompact ∘ c := by
      funext t
      rw [← D.cartanSource.group_eq]
      exact congrArg (C).toMaximalCompact (D.cartanSource.compact.equiv.apply_symm_apply (c t))
    rwa [he]
  obtain ⟨Y,hY,he⟩ := D.cartanSource.lift_velocity (c := k ∘ c) H.property ht
  have hy : γ.cartanPart (s) ((E) Y) = H := by
    apply γ.cartanPart_eq
    rw [D.cartanSource.lieEquiv_val,he,sub_self]; exact Submodule.zero_mem _
  have hd := V.isGKModule.2.2.1 (k ∘ c) Y hY x e.toLinearMap
  have hlie : e.toLinearMap (V.lieAction Y x) = γ.polarizationWeight (S) H := by
    unfold V
    rw [D.cuspidalInput_lie,map_smul,hx,smul_eq_mul,mul_one,D.splitFirst_inputWeight hp hv,hy]
  rw [hlie] at hd
  exact hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => (hk (c t)).symm)

set_option maxHeartbeats 900000 in
theorem splitFirst_value {M : ModuleRep.{v,u,z} R.harishChandraPair}
    (hm : IsDerivedRightAdjointValue (P.cuspidalMap D.borel) D.borel.degree
      (P.cuspidalInput ν D.borel D.line) M) : γ.IsPolarizationValue.{u,v,w,z} (S) M := by
  let d := D.splitFirst_differential hp hv
  refine ⟨s,d,?_⟩
  rw [← D.splitFirst_degree hp]
  refine (D.cartanSource.derived_iff (B) (D.cuspidalMap_range hp) ?_).mp hm
  refine ⟨(D.inputEquiv ν).trans ULift.moduleEquiv.symm,?_,?_⟩
  · intro k x
    rw [D.cuspidalInput_group,map_smul,D.splitFirst_character hp]
    rfl
  · intro X x
    rw [D.cuspidalInput_lie,map_smul,D.splitFirst_inputWeight hp hv]
    rfl
end CuspidalPresentation
end Langlands.RealReductive.VoganCharacterData
