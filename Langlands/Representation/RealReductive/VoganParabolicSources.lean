import Langlands.Representation.RealReductive.VoganCutTransport
import Langlands.Representation.RealReductive.VoganCuspidalWeight
import Langlands.Representation.RealReductive.VoganDerivedCharacter

/-! # Compact Cartan sources for both orders of parabolic induction -/
noncomputable section
set_option autoImplicit false
open scoped TensorProduct
namespace Langlands.RealReductive
open Langlands.Archimedean HarishChandraPair
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  {γ : VoganCharacterData R}

namespace VoganThetaParabolic
variable (Q : VoganThetaParabolic R)

theorem parabolic_tangent_mem {c : ℝ → Q.levi.group.maximalCompact} {x : Q.lie}
    (h : Q.parabolicPair.IsTangent c x) : x ∈ Q.parabolicPair.kAlgebra := by
  have ht := Q.projectionMap_isGeometric.2 c x h
  have hk := Q.levi.group.harishChandraPair_isCompatible.tangent_mem_kAlgebra _ _ ht
  refine ⟨Q.projection x,hk,?_⟩
  change Q.leviToLie (Q.projection x) = x
  change R.IsPairTangent (fun t => Q.levi.compactInclusion (c t)) x.val at h
  obtain ⟨_,X,he,_⟩ := h
  let Y : Q.levi.group.lieAlgebra := ⟨X,Q.mem_levi_of_real X (he ▸ x.property)⟩
  have ex : x = Q.leviToLie ((1 : ℂ) ⊗ₜ[ℝ] Y) := Subtype.ext he
  rw [ex,Q.projection_leviToLie]

end VoganThetaParabolic

namespace ParabolicPair
variable (P : ParabolicPair R)

theorem zeroSection_val (Y : P.zeroLevi.complexLieAlgebra) :
    (P.complexParabolicZeroLeviInclusion Y).val = P.zeroLeviRealization.complexInclusion Y := by
  induction Y using TensorProduct.inductionOn with
  | tmul c X => rfl
  | add X Y hx hy =>
    erw [map_add,map_add]
    exact congrArg₂ (· + ·) hx hy

variable (Q : VoganThetaParabolic P.zeroLevi)
local notation "T" => P.realSplitInduction.pullLie Q.standardMap

theorem cuspidalMap_val (x : T) : (P.cuspidalMap Q).lieHom x = x.val.2.val := rfl

theorem cuspidalMap_section (x : Q.lie) :
    (P.cuspidalMap Q).lieHom (P.realSplitInduction.pullSectionLie Q.standardMap x) =
      P.zeroLeviRealization.complexInclusion x.val := P.zeroSection_val x.val

theorem cuspidalMap_injective : Function.Injective (P.cuspidalMap Q).lieHom := by
  intro x y he
  have h : x.val.2 = y.val.2 := Subtype.ext he
  have hx : P.zeroProjectionLie x.val.2 = x.val.1.val := x.property
  have hy : P.zeroProjectionLie y.val.2 = y.val.1.val := y.property
  exact Subtype.ext (Prod.ext (Subtype.ext (hx.symm.trans ((congrArg P.zeroProjectionLie h).trans hy))) h)

theorem mem_cuspidalMap_range (z : R.complexLieAlgebra) :
    z ∈ LinearMap.range (P.cuspidalMap Q).lieHom.toLinearMap ↔
    ∃ x : P.complexParabolicLie, x.val = z ∧ P.zeroProjectionLie x ∈ Q.lie := by
  constructor
  · rintro ⟨x,rfl⟩
    have hx : P.zeroProjectionLie x.val.2 = x.val.1.val := x.property
    exact ⟨x.val.2,rfl,hx.symm ▸ x.val.1.property⟩
  · rintro ⟨x,rfl,hx⟩
    exact ⟨⟨(⟨P.zeroProjectionLie x,hx⟩,x),rfl⟩,rfl⟩

end ParabolicPair

namespace VoganCharacterData.CuspidalPresentation
variable {P : ParabolicPair R} (D : CuspidalPresentation.{u,v,w} γ P)

set_option maxHeartbeats 800000 in
/-- Inducing in the zero Levi first gives a pair with the ambient compact Cartan. -/
def cartanSource : γ.cartan.CartanSource D.borel.levi.group (P.cuspidalMap D.borel) where
  compact := ⟨D.compactCartanEquiv,fun k => by rw [D.borel.levi.toUnits_eq]; rfl⟩
  group_eq _ := rfl
  geometric := P.cuspidalMap_isGeometric D.borel
  inj := P.cuspidalMap_injective D.borel
  compact_mem := by
    rintro _ ⟨_,⟨Y,hY,rfl⟩,rfl⟩
    change (P.cuspidalMap D.borel).lieHom
      (P.realSplitInduction.pullSectionLie D.borel.standardMap (D.borel.leviToLie Y)) ∈ γ.cartan.complexLie
    rw [P.cuspidalMap_section]
    have hy : D.borel.levi.complexInclusion Y ∈ D.cartan.complexLie := by
      rw [← D.range_eq]; exact ⟨Y,rfl⟩
    exact (D.inclusion_eq ⟨_,hy⟩) ▸ (D.inclusion ⟨_,hy⟩).property
  tangent_mem := by
    rintro c _ ⟨x,hx,rfl⟩
    exact ⟨x,D.borel.parabolic_tangent_mem hx,rfl⟩
  lift c y hy := ⟨_,D.borel.leviToLie y,D.borel.leviSection_isGeometric.2 c y hy,rfl⟩

end VoganCharacterData.CuspidalPresentation

namespace VoganThetaParabolic
variable (Q : VoganThetaParabolic R) (P : ParabolicPair Q.levi.group)

theorem mixedMap_val (x : Q.mixedLie P) : (Q.mixedMap P).lieHom x = x.val.val := rfl

theorem mixedMap_section (x : P.complexParabolicLie) :
    (Q.mixedMap P).lieHom (Q.mixedSectionLie P x) = Q.levi.complexInclusion x.val := rfl

theorem mem_mixedMap_range (z : R.complexLieAlgebra) :
    z ∈ LinearMap.range (Q.mixedMap P).lieHom.toLinearMap ↔
    ∃ x : Q.lie, x.val = z ∧ Q.projection x ∈ P.complexParabolicLie := by
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨x.val,rfl,x.property⟩
  · rintro ⟨x,rfl,hx⟩
    exact ⟨⟨x,hx⟩,rfl⟩

end VoganThetaParabolic

namespace VoganCharacterData.HasThetaStableData
variable {Q : VoganThetaParabolic R} {P : ParabolicPair Q.levi.group}
  {δ : P.zeroLeviSubgroup →* ℂˣ} {ν : P.ComplexDual} (h : γ.HasThetaStableData Q P δ ν)

include h in
theorem zeroLevi_complex_mem (Y : P.zeroLevi.complexLieAlgebra) :
    Q.levi.complexInclusion (P.zeroLeviRealization.complexInclusion Y) ∈ γ.cartan.complexLie := by
  induction Y using TensorProduct.inductionOn with
  | add X Y hx hy => erw [map_add,map_add]; exact γ.cartan.complexLie.add_mem hx hy
  | tmul c Z =>
    have he := γ.cartan.complexLie.smul_mem c (γ.cartan.ofReal ⟨_,(h.zeroLevi_mem_compactLie Z).1⟩).property
    simp only [VoganCartan.ofReal,TensorProduct.smul_tmul',smul_eq_mul,mul_one] at he
    exact he

set_option maxHeartbeats 800000 in
/-- Real induction inside the theta-stable Levi gives a second Cartan source. -/
def cartanSource : γ.cartan.CartanSource P.zeroLevi (Q.mixedMap P) where
  compact := ⟨h.compactCartanEquiv,fun k => by
    change R.toUnits _ = Q.levi.group.toUnits (k.val : R.complexLieNormalizer Q.lie)
    rw [Q.levi.toUnits_eq]; rfl⟩
  group_eq _ := rfl
  geometric := Q.mixedMap_isGeometric P
  inj := fun _ _ he => Subtype.ext (Subtype.ext he)
  compact_mem := by
    rintro _ ⟨_,⟨Y,hY,rfl⟩,rfl⟩
    change (Q.mixedMap P).lieHom (Q.mixedSectionLie P (P.complexParabolicZeroLeviInclusion Y)) ∈ _
    rw [Q.mixedMap_section,P.zeroSection_val]
    exact h.zeroLevi_complex_mem Y
  tangent_mem := by
    rintro c _ ⟨_,⟨Y,hY,rfl⟩,rfl⟩
    exact ⟨_,⟨Y,P.zeroLevi.harishChandraPair_isCompatible.tangent_mem_kAlgebra c Y hY,rfl⟩,rfl⟩
  lift c y hy := ⟨_,_,⟨y,hy,rfl⟩,rfl⟩

end VoganCharacterData.HasThetaStableData
end Langlands.RealReductive
