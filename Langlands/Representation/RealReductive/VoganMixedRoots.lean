import Langlands.Representation.RealReductive.VoganParabolicSources
import Langlands.Representation.RealReductive.VoganSplitNilradical
import Langlands.Representation.RealReductive.VoganAlignedChamber

/-! # Root spaces of the mixed parabolic for the compact-first chamber -/
noncomputable section
set_option autoImplicit false
open scoped TensorProduct
namespace Langlands.RealReductive
open Langlands.Archimedean HarishChandraPair RealReductiveGroup
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}

namespace VoganCartan
variable {C : VoganCartan R} {H : Type v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  {D : RealReductiveGroup A H} {L : Type u} [LieRing L] [LieAlgebra ℂ L]
  {P : HarishChandraPair D.maximalCompact L} {i : P.RelativePairHom R.harishChandraPair}

/-- A Cartan source covers the complex Cartan once the split directions lift. -/
theorem CartanSource.cartan_le_range (F : C.CartanSource D i)
    (hs : ∀ X : C.splitLie, (1 : ℂ) ⊗ₜ[ℝ] X.val ∈ LinearMap.range i.lieHom.toLinearMap) :
    C.complexLie ≤ LinearMap.range i.lieHom.toLinearMap := by
  let U := LinearMap.range i.lieHom.toLinearMap
  have hk (X : C.compactLie) : (1 : ℂ) ⊗ₜ[ℝ] X.val ∈ U := by
    let c : ℝ → C.compactSubgroup := fun t => ⟨R.exp (t • X.val),
      C.exp_mem_subgroup (C.lie.smul_mem t X.2.1),R.exp_mem_maximalCompact (R.realKAlgebra.smul_mem t X.2.2)⟩
    have he : (fun t => i.groupHom (F.compact.equiv.symm (c t))) =
        R.maximalCompactOneParameter X.2.2 := by
      funext t
      rw [← F.group_eq,F.compact.equiv.apply_symm_apply]
      rfl
    obtain ⟨y,_,hy⟩ := F.lift_velocity (c := fun t => F.compact.equiv.symm (c t))
      (C.ofReal ⟨X,X.2.1⟩).property (by rw [he]; exact R.isPairTangent_maximalCompactOneParameter X.2.2)
    exact ⟨y,hy⟩
  intro x hx
  refine C.complexLie_induction (p := fun y => y.val ∈ U) ?_ U.zero_mem
    (fun _ _ => U.add_mem) (fun c _ => U.smul_mem c) ⟨x,hx⟩
  intro X
  obtain ⟨K,T,hK,hT,rfl⟩ := exists_cartan_compact_add_split C.thetaStable X
  rw [show C.ofReal (K + T) = C.ofReal K + C.ofReal T from map_add C.ofRealLinear K T]
  exact U.add_mem (hk ⟨K,K.2,hK⟩) (hs ⟨T,T.2,hT⟩)

theorem rootSum_union (C : VoganCartan R) (S T : Set (Module.Dual ℂ C.complexLie)) :
    C.rootSum (S ∪ T) = C.rootSum S ⊔ C.rootSum T := iSup_union
end VoganCartan

theorem ParabolicPair.complexNilradical_le_of_real (P : ParabolicPair R)
    {U : Submodule ℂ R.complexLieAlgebra}
    (h : ∀ X : R.lieAlgebra, (X : A) ∈ P.nilradical → (1 : ℂ) ⊗ₜ[ℝ] X ∈ U) :
    P.complexNilradical.toSubmodule ≤ U := by
  rw [P.complexNilradical_toSubmodule,Submodule.baseChange_eq_span,Submodule.span_le]
  rintro _ ⟨x,hx,rfl⟩
  exact h x hx

/-- The sum in the ambient Lie algebra of the theta-stable nilradical and
that of the real parabolic inside its Levi. -/
def VoganThetaParabolic.mixedRadical (Q : VoganThetaParabolic R) (B : ParabolicPair Q.levi.group) :
    Submodule ℂ R.complexLieAlgebra := Q.ambientNilradical ⊔
      B.complexNilradical.toSubmodule.map Q.levi.complexInclusion.toLinearMap

namespace VoganCharacterData.HasThetaStableData
variable {γ : VoganCharacterData R} {Q : VoganThetaParabolic R} {B : ParabolicPair Q.levi.group}
  {δ : B.zeroLeviSubgroup →* ℂˣ} {ν : B.ComplexDual} (h : γ.HasThetaStableData Q B δ ν)
local notation "C" => γ.cartan

include h in
set_option maxHeartbeats 900000 in
theorem mixedMap_range : LinearMap.range (Q.mixedMap B).lieHom.toLinearMap = (C).complexLie ⊔ Q.mixedRadical B := by
  have ha : B.splitPart = (C).ambientSplitLie := h.2.2.2.2.2.2.1.choose
  let V := (C).complexLie ⊔ Q.mixedRadical B
  have hm : Q.ambientNilradical ≤ V := le_sup_of_le_right le_sup_left
  have hn : B.complexNilradical.toSubmodule.map Q.levi.complexInclusion.toLinearMap ≤ V :=
    le_sup_of_le_right le_sup_right
  apply le_antisymm
  · rintro _ ⟨Z,rfl⟩
    obtain ⟨X,N,rfl⟩ := Q.exists_mixedSection_add_nil B Z
    rw [map_add]
    refine V.add_mem ?_ (hm ⟨N.val,N.property,rfl⟩)
    let S := V.comap (Q.levi.complexInclusion.toLinearMap.comp B.complexParabolicLie.incl.toLinearMap)
    refine B.complexParabolicLie_le_of_directions S ?_ ?_ ?_ X
    · intro Y
      change Q.levi.complexInclusion (B.complexParabolicZeroLeviInclusion ((1 : ℂ) ⊗ₜ[ℝ] Y)).val ∈ V
      rw [B.zeroSection_val]
      exact Submodule.mem_sup_left (h.zeroLevi_complex_mem _)
    · intro H
      obtain ⟨Y,hY,e⟩ := ha.le H.property
      have he : Y = Q.levi.lieInclusion (B.splitLieMap H) := Subtype.ext e
      exact Submodule.mem_sup_left ((C).ofReal ⟨_,he ▸ hY.1⟩).property
    · intro Y hY
      exact hn ⟨_,B.one_tmul_mem_complexNilradical (Y := Y) hY,rfl⟩
  refine sup_le (h.cartanSource.cartan_le_range ?_) (sup_le ?_ ?_)
  · intro X
    let H : B.splitPart := ⟨(X.val : A),ha.ge (Submodule.mem_map_of_mem X.property)⟩
    exact ⟨Q.mixedSectionLie B (B.realParabolicSplitVector H),rfl⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨Q.mixedNil B ⟨x,hx⟩,rfl⟩
  · rw [Submodule.map_le_iff_le_comap]
    apply B.complexNilradical_le_of_real
    intro Y hY
    exact ⟨Q.mixedSectionLie B (B.realParabolicNilVector Y hY),rfl⟩
end VoganCharacterData.HasThetaStableData

namespace VoganCharacterData
variable (γ : VoganCharacterData R) (P : ParabolicPair R) (hp : P.splitPart = γ.cartan.ambientSplitLie)
local notation "C" => γ.cartan
local notation "Q" => γ.thetaParabolic
local notation "B" => γ.alignedPair P hp
local notation "W" => Module.Dual ℂ γ.cartan.complexLie

theorem thetaLevi_range : LinearMap.range (Q).levi.complexInclusion.toLinearMap =
    (C).rootSum (insert 0 {α : W | (C).IsRoot α ∧ γ.compactDegree α = 0}) := by
  rw [γ.thetaParabolic_hasRootGeometry.2.2.1,(C).rootSum_zero_insert]
  congr 1
  apply congrArg (C).rootSum
  ext α
  exact and_congr_right fun ha => γ.zeroCoroot_iff ha

theorem thetaNilradical_eq : (Q).ambientNilradical =
    (C).rootSum {α : W | (C).IsRoot α ∧ 0 < γ.compactDegree α} := by
  rw [γ.thetaParabolic_hasRootGeometry.2.2.2]
  apply congrArg (C).rootSum
  ext α
  exact γ.isParabolicRoot_iff α

set_option maxHeartbeats 900000 in
theorem mixedRadical_eq : (Q).mixedRadical (B) = (C).rootSum (γ.compactFirst P hp) := by
  rw [VoganThetaParabolic.mixedRadical,γ.thetaNilradical_eq,
    γ.map_complexNilradical_eq P hp (B) (Q).levi.complexInclusion (Q).leviInclusion_injective rfl
      γ.thetaLevi_range,← (C).rootSum_union]
  apply congrArg (C).rootSum
  ext α
  constructor
  · rintro (h|⟨⟨ha,hs⟩,h⟩)
    · exact ⟨h.1,Or.inl h.2⟩
    rcases h with he|hc
    · exact (ha.1 he).elim
    exact ⟨ha,Or.inr ⟨hc.2,hs⟩⟩
  · rintro ⟨ha,hc|⟨hc,hs⟩⟩
    · exact Or.inl ⟨ha,hc⟩
    exact Or.inr ⟨⟨ha,hs⟩,Or.inr ⟨ha,hc⟩⟩

theorem aligned_mixedMap_range {δ : (B).zeroLeviSubgroup →* ℂˣ} {ν : (B).ComplexDual}
    (h : γ.HasThetaStableData (Q) (B) δ ν) :
    LinearMap.range ((Q).mixedMap (B)).lieHom.toLinearMap = (C).rootSum (insert 0 (γ.compactFirst P hp)) := by
  rw [h.mixedMap_range,γ.mixedRadical_eq P hp,(C).rootSum_zero_insert]
end VoganCharacterData
end Langlands.RealReductive
