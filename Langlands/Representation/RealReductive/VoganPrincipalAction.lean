import Langlands.Representation.RealReductive.VoganPrincipalLine
import Langlands.Representation.RealReductive.VoganNilDifferential
import Langlands.Representation.RealReductive.FiniteCentralCoverLieEquiv

/-! # Scalar actions and maps to the principal inducing line -/

noncomputable section
open scoped TensorProduct
namespace Langlands.RealReductive
open Langlands.Archimedean.HarishChandraPair

attribute [local instance 100] LieRing.ofAssociativeRing
universe u v w z
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  {Q : VoganThetaParabolic R} {P : ParabolicPair Q.levi.group}

namespace VoganThetaParabolic
variable (Q) (P : ParabolicPair Q.levi.group)

/-- The determinant of the full theta-stable nilradical times the real inducing character. -/
def mixedCharacter (δ : P.zeroLeviSubgroup →* ℂˣ) : P.zeroLevi.maximalCompact →* ℂˣ :=
  (LinearMap.det.comp (Q.nilAction.comp P.zeroLeviCompactMap)).toHomUnits *
    δ.comp P.zeroLevi.maximalCompact.subtype

theorem mixedInput_section (W : ModuleRep.{v,u,w} P.realParabolicPair)
    (X : P.complexParabolicLie) (x : W.Space) :
    (Q.mixedInput P W).lieAction (Q.mixedSectionLie P X) x =
      W.lieAction X x + Q.nilModule.detDifferential (Q.leviToLie X) • x := by
  change W.lieAction (Q.mixedProjectionLie P (Q.mixedSectionLie P X)) x +
    Q.nilModule.detDifferential (Q.leviToLie X) • x = _
  rw [Q.mixedProjection_section]

theorem mixedInput_nil (W : ModuleRep.{v,u,w} P.realParabolicPair)
    (N : Q.nilradical) (x : W.Space) : (Q.mixedInput P W).lieAction (Q.mixedNil P N) x = 0 := by
  have he : Q.mixedProjectionLie P (Q.mixedNil P N) = 0 := Subtype.ext N.prop
  change W.lieAction (Q.mixedProjectionLie P (Q.mixedNil P N)) x +
    Q.nilModule.detDifferential N.val • x = 0
  rw [he,map_zero,LinearMap.zero_apply,Q.nilDifferential_nil,zero_smul,add_zero]

end VoganThetaParabolic

namespace VoganCharacterData.HasThetaStableData
variable {γ : VoganCharacterData R} {δ : P.zeroLeviSubgroup →* ℂˣ} {ν : P.ComplexDual}
  (h : γ.HasThetaStableData Q P δ ν)

theorem principalLine_group (k : P.zeroLevi.maximalCompact)
    (x : (principalLine.{u,v,w} h).Space) :
    (principalLine.{u,v,w} h).groupAction k x = (Q.mixedCharacter P δ k : ℂ) • x := by
  apply Subtype.ext
  change LinearMap.det (Q.nilAction (P.zeroLeviCompactMap k)) •
    (liftedCharacter.{u,v,w} h).action k.val x.val =
    (LinearMap.det (Q.nilAction (P.zeroLeviCompactMap k)) * (δ k.val : ℂ)) • x.val
  erw [liftedCharacter_action.{u,v,w} h k.val x.val,smul_smul]
  rfl

theorem principalLine_split (H : P.splitPart) (x : (principalLine.{u,v,w} h).Space) :
    (principalLine.{u,v,w} h).lieAction (Q.mixedSectionLie P (P.realParabolicSplitVector H)) x =
      (ν H + (P.rho H : ℂ)) • x := by
  unfold principalLine
  erw [Q.mixedInput_section P (P.realParabolicCoefficient
    (hilbertPairModule P.zeroLevi (liftedCharacter.{u,v,w} h)) ν), Q.nilDifferential_split, zero_smul, add_zero]
  exact P.realParabolicCoefficientLie_split (hilbertPairModule P.zeroLevi (liftedCharacter.{u,v,w} h)) ν H x

theorem principalLine_realNil (Y : Q.levi.group.lieAlgebra) (hY : (Y : A) ∈ P.nilradical)
    (x : (principalLine.{u,v,w} h).Space) :
    (principalLine.{u,v,w} h).lieAction
      (Q.mixedSectionLie P (P.realParabolicNilVector Y hY)) x = 0 := by
  unfold principalLine
  erw [Q.mixedInput_section P (P.realParabolicCoefficient
    (hilbertPairModule P.zeroLevi (liftedCharacter.{u,v,w} h)) ν), Q.nilDifferential_realNil, zero_smul, add_zero]
  exact P.realParabolicCoefficientLie_nil (hilbertPairModule P.zeroLevi (liftedCharacter.{u,v,w} h)) ν Y hY x

theorem principalLine_nil (N : Q.nilradical) (x : (principalLine.{u,v,w} h).Space) :
    (principalLine.{u,v,w} h).lieAction (Q.mixedNil P N) x = 0 :=
  Q.mixedInput_nil P (P.realParabolicCoefficient
    (hilbertPairModule P.zeroLevi (liftedCharacter.{u,v,w} h)) ν) N x

include h in
/-- The zero Levi of the minimal pair has only compact real directions. -/
theorem zeroLevi_compact (Y : P.zeroLevi.lieAlgebra) : Y ∈ P.zeroLevi.realKAlgebra := by
  rw [P.zeroLevi.mem_realKAlgebra_iff_exp_smul]
  intro t
  rw [P.zeroLevi_maximalCompact]
  exact P.mem_maximalCompact_of_mem_zeroLeviSubgroup h.isMinimal (P.zeroLevi.exp (t • Y)).prop

set_option maxHeartbeats 800000 in
/-- Covariance on the compact group, the normalized split relation and vanishing on both
nilradicals suffice for a map to the principal inducing line to intertwine. -/
theorem intertwines_principalLine (W : ModuleRep.{v,u,z} (Q.mixedPair P))
    (f : W.Space →ₗ[ℂ] (principalLine.{u,v,w} h).Space)
    (hk : ∀ k x, f (W.groupAction k x) = (Q.mixedCharacter P δ k : ℂ) • f x)
    (ha : ∀ H x, f (W.lieAction (Q.mixedSectionLie P (P.realParabolicSplitVector H)) x) =
      (ν H + (P.rho H : ℂ)) • f x)
    (hn : ∀ Y hY x, f (W.lieAction (Q.mixedSectionLie P (P.realParabolicNilVector Y hY)) x) = 0)
    (hu : ∀ N x, f (W.lieAction (Q.mixedNil P N) x) = 0) :
    W.Intertwines (principalLine.{u,v,w} h) f := by
  let U := principalLine.{u,v,w} h
  have hg (k x) : f (W.groupAction k x) = U.groupAction k (f x) :=
    (hk k x).trans (principalLine_group.{u,v,w} h k (f x)).symm
  refine ⟨hg, fun Z x => ?_⟩
  change f (W.lieAction Z x) = U.lieAction Z (f x)
  obtain ⟨X,N,rfl⟩ := Q.exists_mixedSection_add_nil P Z
  rw [map_add,map_add,LinearMap.add_apply,LinearMap.add_apply,map_add,hu,
    show U.lieAction (Q.mixedNil P N) (f x) = 0 from principalLine_nil.{u,v,w} h N (f x),add_zero,add_zero]
  let a := f.comp ((LinearMap.applyₗ (R := ℂ) x).comp W.lieAction.toLinearMap)
  let b := (LinearMap.applyₗ (R := ℂ) (f x)).comp U.lieAction.toLinearMap
  let S := LinearMap.ker ((a-b).comp (Q.mixedSectionLie P).toLinearMap)
  have hs (Y : P.complexParabolicLie) : Y ∈ S ↔
      f (W.lieAction (Q.mixedSectionLie P Y) x) = U.lieAction (Q.mixedSectionLie P Y) (f x) :=
    by
      change _ ∈ LinearMap.ker _ ↔ a (Q.mixedSectionLie P Y) = b (Q.mixedSectionLie P Y)
      rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.sub_apply, sub_eq_zero]
      rfl
  apply (hs X).mp
  refine P.complexParabolicLie_le_of_directions S ?_ ?_ ?_ X
  · intro Y
    apply (hs _).mpr
    let g := P.zeroLevi.maximalCompactOneParameter (h.zeroLevi_compact Y)
    let D := Q.mixedSectionLie P (P.complexParabolicZeroLeviInclusion ((1 : ℂ) ⊗ₜ[ℝ] Y))
    have ht : (Q.mixedPair P).IsTangent g D :=
      ⟨_,⟨_,P.zeroLevi.isPairTangent_maximalCompactOneParameter (h.zeroLevi_compact Y),rfl⟩,rfl⟩
    let l := (principalLineEquiv.{u,v,w} h).toLinearMap
    have hw := W.isGKModule.2.2.1 g D ht x (l.comp f)
    simp only [LinearMap.comp_apply,hg] at hw
    apply (principalLineEquiv.{u,v,w} h).injective
    exact hw.unique (U.isGKModule.2.2.1 g D ht (f x) l)
  · intro H
    exact (hs _).mpr ((ha H x).trans (principalLine_split.{u,v,w} h H (f x)).symm)
  · intro Y hY
    exact (hs _).mpr ((hn Y hY x).trans (principalLine_realNil.{u,v,w} h Y hY (f x)).symm)

end VoganCharacterData.HasThetaStableData
end Langlands.RealReductive
