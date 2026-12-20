import Langlands.Representation.RealReductive.VoganModelDifferential
import Langlands.Representation.RealReductive.VoganCosetExtension

/-! # Transferring the compact Levi map to the full compact group -/

noncomputable section
set_option autoImplicit false
namespace Langlands.RealReductive
open CompactExtension Langlands.Archimedean.HarishChandraPair
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v w z
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  {γ : VoganCharacterData R} {Q : VoganThetaParabolic R}
local notation "K₀" => Subgroup.connectedComponentOfOne R.maximalCompact
local notation "j" => Q.levi.compactInclusion
namespace VoganThetaParabolic

variable (Q) in
/-- The compact Levi type with the determinant twist used for transfer. -/
def transferGroup (μ : VoganCompactType.{u,v,w} Q.levi.group) :
    Representation ℂ Q.levi.group.maximalCompact μ.module.Space where
  toFun k := Q.transferDeterminant k • μ.module.groupAction k
  map_one' := by rw [map_one,map_one,one_smul]
  map_mul' k l := by
    rw [map_mul,map_mul,smul_mul_assoc,mul_smul_comm,smul_smul]

variable (μ : VoganCompactType.{u,v,w} Q.levi.group) (τ : VoganCompactType.{u,v,z} R.compactModel)
local notation "θ" => modelAction R τ
local notation "ρ" => Q.transferGroup μ
local notation "D" => modelDifferential R τ
local notation "M" => moduleRep R τ

theorem compactNilSpace_ad (a : Q.levi.group.maximalCompact) {X : R.kAlgebra}
    (hx : X ∈ Q.compactNilSpace) : R.compactPair.ad ((j) a) X ∈ Q.compactNilSpace := by
  change X.val ∈ Q.ambientNilradical at hx
  obtain ⟨Y,hy,hxy⟩ := hx
  change R.pairAdjoint ((j) a) X.val ∈ Q.ambientNilradical
  rw [← hxy]
  exact ⟨Q.parabolicAdjoint a Y,Q.ad_mem_nilradical a Y hy,rfl⟩

set_option maxHeartbeats 1200000 in
theorem cosetLift_nil (f : μ.module.Space →ₗ[ℂ] τ.module.Space)
    (hf : ∀ (s : K₀) (a : Q.levi.group.maximalCompact), s.val = (j) a →
      ∀ x, f ((ρ) a x) = (θ) s (f x))
    (hn : ∀ E ∈ Q.compactNilSpace, ∀ x, (D) E (f x) = 0)
    {X : R.kAlgebra} (hx : X ∈ Q.compactNilSpace) (x : μ.module.Space) :
    differential R τ X (cosetLift (j) (ρ) (θ) f hf x) = 0 := by
  refine Subtype.ext (funext fun k => ?_)
  change (D) (R.compactPair.ad k X) ((cosetLift (j) (ρ) (θ) f hf x).val k) = 0
  by_cases h : ∃ (s : K₀) (a : Q.levi.group.maximalCompact), k = s.val * (j) a
  · obtain ⟨s,a,rfl⟩ := h
    rw [cosetLift_mul,map_mul,Module.End.mul_apply]
    let Y := R.compactPair.ad ((j) a) X
    let y := f ((ρ) a x)
    have had := congrArg τ.module.lieAction (R.modelPairLie_ad s Y)
    refine (LinearMap.congr_fun had ((θ) s y)).trans
      ((τ.module.isGKModule.2.2.2 (R.modelCompact s) (R.modelPairLie Y) y).symm.trans ?_)
    change (θ) s ((D) Y y) = 0
    rw [show (D) Y y = 0 from hn Y (Q.compactNilSpace_ad a hx) _,map_zero]
  · rw [cosetLift_zero _ _ _ _ _ h,map_zero]

set_option maxHeartbeats 1200000 in
theorem HasRootGeometry.extend_bottom (h : Q.HasRootGeometry γ.cartan γ.weight)
    (f : μ.module.Space →ₗ[ℂ] τ.module.Space) (hf : f ≠ 0)
    (hi : ∀ X v, f (Q.transferLie μ X v) = (D) (Q.compactLieInclusion X) (f v))
    (hn : ∀ E ∈ Q.compactNilSpace, ∀ x, (D) E (f x) = 0) :
    ∃ g : μ.module.Space →ₗ[ℂ] (M).Space, g ≠ 0 ∧
      (∀ (a : Q.levi.group.maximalCompact) (x : μ.module.Space), Q.transferDeterminant a • g (μ.module.groupAction a x) =
        (M).groupAction ((j) a) (g x)) ∧
      ∀ E ∈ Q.compactNilSpace, ∀ x, (M).lieAction E (g x) = 0 := by
  have hc (s : K₀) (a : Q.levi.group.maximalCompact) (he : s.val = (j) a) (x : μ.module.Space) :
      f ((ρ) a x) = (θ) s (f x) := by
    change f (Q.transferDeterminant a • μ.module.groupAction a x) = _
    rw [map_smul]
    exact h.model_intertwines μ τ f hi a (R.modelCompact s) he x
  let g := cosetLift (j) (ρ) (θ) f hc
  refine ⟨g,fun hz => hf ?_,fun a x => ?_,fun E he x => Q.cosetLift_nil μ τ f hc hn he x⟩
  · apply LinearMap.ext
    intro x
    have he := cosetLift_one (j) (ρ) (θ) f hc x
    change (g x).val 1 = f x at he
    have hg : g = 0 := hz
    rw [hg] at he
    exact he.symm
  · change Q.transferDeterminant a • g (μ.module.groupAction a x) = _
    rw [← map_smul]
    exact cosetLift_action (j) (ρ) (θ) f hc a x

end VoganThetaParabolic

namespace VoganCharacterData
variable {P : ParabolicPair Q.levi.group} {δ : P.zeroLeviSubgroup →* ℂˣ} {ν : P.ComplexDual}
  {μ : VoganCompactType.{u,v,0} Q.levi.group}

set_option maxHeartbeats 1200000 in
theorem IsFineCompactLabel.exists_bottom_module (hm : γ.IsFineCompactLabel Q P δ ν μ)
    (h : Q.HasRootGeometry γ.cartan γ.weight) :
    ∃ (T : ModuleRep.{v,u,max v u} R.compactPair) (g : μ.module.Space →ₗ[ℂ] T.Space), g ≠ 0 ∧
      (∀ (a : Q.levi.group.maximalCompact) (x : μ.module.Space), Q.transferDeterminant a • g (μ.module.groupAction a x) =
        T.groupAction ((j) a) (g x)) ∧
      ∀ E ∈ Q.compactNilSpace, ∀ x, T.lieAction E (g x) = 0 := by
  obtain ⟨B⟩ := γ.exists_bottomCartan
  obtain ⟨H⟩ := B.exists_matchingHighest h hm
  let τ : VoganCompactType.{u,v,u} R.compactModel := ⟨H.test,H.finite,H.irred.1,fun W _ => H.irred.2 W⟩
  obtain ⟨f,hf,hi,hn⟩ := H.exists_nil_map
  exact ⟨moduleRep R τ,h.extend_bottom μ τ f hf hi hn⟩

end VoganCharacterData
end Langlands.RealReductive
