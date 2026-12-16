import Langlands.Representation.RealReductive.VoganPrincipalAction
import Langlands.Representation.RealReductive.VoganTransferDeterminant

/-! # The compact Cartan character in the mixed inducing line -/

noncomputable section
namespace Langlands.RealReductive

universe u v
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}

namespace VoganThetaParabolic
variable (Q : VoganThetaParabolic R)

/-- The compact part of the theta-stable nilradical. -/
def compactNilradical : Submodule ℂ R.complexLieAlgebra :=
  Q.ambientNilradical ⊓ R.kAlgebra.toSubmodule

theorem degree_eq_finrank : Q.degree = Module.finrank ℂ Q.compactNilradical := rfl

theorem pairAdjoint_mem_compactNilradical (k : Q.levi.group.maximalCompact)
    (Y : R.complexLieAlgebra) (hY : Y ∈ Q.compactNilradical) :
    R.pairAdjoint (Q.levi.compactInclusion k) Y ∈ Q.compactNilradical := by
  obtain ⟨⟨X,hX,rfl⟩,hk⟩ := hY
  exact ⟨⟨Q.parabolicAdjoint k X, Q.ad_mem_nilradical k X hX, rfl⟩,
    R.pairAdjoint_mem_kAlgebra _ hk⟩

/-- The compact Levi acts on the compact part of the nilradical. -/
def compactNilAction : Q.levi.group.maximalCompact →* Module.End ℂ Q.compactNilradical where
  toFun k := (R.pairAdjoint (Q.levi.compactInclusion k)).restrict
    (Q.pairAdjoint_mem_compactNilradical k)
  map_one' := by ext x; simp
  map_mul' k l := by ext x; simp

local notation "B" => R.complexLieAlgebra
local notation "θ" => R.complexLieCartan

/-- Addition identifies the product of the two Cartan eigenspaces with the nilradical. -/
def nilSumEquiv : (Q.compactNilradical × Q.noncompactNilradical) ≃ₗ[ℂ] Q.ambientNilradical := by
  let f : (Q.compactNilradical × Q.noncompactNilradical) →ₗ[ℂ] Q.ambientNilradical :=
    (Submodule.inclusion (show Q.compactNilradical ≤ Q.ambientNilradical from inf_le_left)).coprod
      (Submodule.inclusion (show Q.noncompactNilradical ≤ Q.ambientNilradical from inf_le_left))
  apply LinearEquiv.ofBijective f
  constructor
  · refine (injective_iff_map_eq_zero f).mpr ?_
    rintro ⟨X,Y⟩ h
    have hm : X.val + Y.val = 0 := congrArg Subtype.val h
    have hn := congrArg (θ) hm
    rw [map_add,R.mem_kAlgebra_iff_complexLieCartan.mp X.prop.2,
      ((Q.mem_noncompactNilradical_iff _).mp Y.prop).2,map_zero] at hn
    have hx : X.val = 0 := by
      have he : (2 : ℂ) • X.val = 0 := by
        rw [two_smul,show X.val + X.val = X.val + Y.val + (X.val + -Y.val) by abel,
          hm,hn,add_zero]
      exact (smul_eq_zero.mp he).resolve_left (by norm_num)
    rw [hx,zero_add] at hm
    exact Prod.ext (Subtype.ext hx) (Subtype.ext hm)
  · intro X
    have hm := Q.cartan_mem_ambientNilradical X X.prop
    let Y := (2 : ℂ)⁻¹ • (X.val + θ X)
    let Z := (2 : ℂ)⁻¹ • (X.val - θ X)
    have hy : Y ∈ Q.compactNilradical := by
      refine ⟨Submodule.smul_mem _ _ (Q.ambientNilradical.add_mem X.prop hm),
        R.mem_kAlgebra_iff_complexLieCartan.mpr ?_⟩
      unfold Y
      rw [map_smul,map_add,R.complexLieCartan_involutive X,add_comm]
    have hz : Z ∈ Q.noncompactNilradical := by
      refine (Q.mem_noncompactNilradical_iff Z).mpr
        ⟨Submodule.smul_mem _ _ (Q.ambientNilradical.sub_mem X.prop hm),?_⟩
      unfold Z
      rw [map_smul,map_sub,R.complexLieCartan_involutive X,← smul_neg,neg_sub]
    refine ⟨(⟨Y,hy⟩,⟨Z,hz⟩),Subtype.ext ?_⟩
    change Y + Z = X.val
    unfold Y Z
    rw [← smul_add,show X.val + θ X + (X.val - θ X) = X.val + X.val by abel,
      ← two_smul ℂ,inv_smul_smul₀ (by norm_num : (2 : ℂ) ≠ 0)]

theorem det_nilAction (k : Q.levi.group.maximalCompact) :
    LinearMap.det (Q.nilAction k) =
      LinearMap.det (Q.compactNilAction k) * Q.transferDeterminant k := by
  let e := Q.nilSumEquiv.trans Q.nilEquiv.symm
  let D := (Q.compactNilAction k).prodMap (Q.transferAction k)
  have he : Q.nilAction k = e.toLinearMap.comp (D.comp e.symm.toLinearMap) := by
    ext1 N
    obtain ⟨⟨X,Y⟩,rfl⟩ := e.surjective N
    rw [LinearMap.comp_apply,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.coe_coe,e.symm_apply_apply]
    apply Q.nilEquiv.injective
    have hN (Z : Q.nilradical) : (Q.nilEquiv (Q.nilAction k Z) : B) =
        R.pairAdjoint (Q.levi.compactInclusion k) (Q.nilEquiv Z) := rfl
    have hsum (Z : Q.compactNilradical × Q.noncompactNilradical) :
        (Q.nilEquiv (e Z) : B) = Z.1.val + Z.2.val := by
      unfold e
      rw [LinearEquiv.trans_apply,Q.nilEquiv.apply_symm_apply]
      rfl
    apply Subtype.ext
    rw [hN,hsum,hsum,map_add]
    rfl
  rw [he,LinearMap.det_conj]
  exact LinearMap.det_prodMap _ _

end VoganThetaParabolic

namespace VoganCharacterData.HasThetaStableData
variable {γ : VoganCharacterData R} {Q : VoganThetaParabolic R}
  {P : ParabolicPair Q.levi.group} {δ : P.zeroLeviSubgroup →* ℂˣ} {ν : P.ComplexDual}
  (h : γ.HasThetaStableData Q P δ ν)

/-- Compact zero-Levi elements identified with the original compact Cartan. -/
def compactCartanEquiv : P.zeroLevi.maximalCompact ≃* γ.cartan.compactSubgroup := by
  have he := h.2.2.2.2.1
  let f : P.zeroLevi.maximalCompact →* γ.cartan.compactSubgroup :=
    { toFun := fun k => ⟨k.val.val,by rw [← he]; exact ⟨_,k.val.prop,rfl⟩⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  refine MulEquiv.ofBijective f ⟨fun _ _ e => Subtype.ext (Subtype.ext
    (Subtype.ext (congrArg (fun t : γ.cartan.compactSubgroup => (t : G)) e))),?_⟩
  rintro ⟨t,ht⟩
  rw [← he] at ht
  obtain ⟨m,hm,rfl⟩ := ht
  have hk : (⟨m,hm⟩ : P.zeroLeviSubgroup) ∈ P.zeroLevi.maximalCompact := by
    rw [P.zeroLevi_maximalCompact]
    exact P.mem_maximalCompact_of_mem_zeroLeviSubgroup h.isMinimal hm
  exact ⟨⟨_,hk⟩,rfl⟩

theorem compactCharacter_eq (k : P.zeroLevi.maximalCompact) :
    (γ.compactCharacter (h.compactCartanEquiv k) : ℂ) =
      (δ k.val : ℂ) * Q.transferDeterminant (P.zeroLeviCompactMap k) := by
  obtain ⟨χ,hχ,stable,he,_⟩ := h.2.2.2.2.2.2.2.2.2
  rw [he, hχ k.val (h.compactCartanEquiv k) rfl]
  congr 1

theorem mixedCharacter_eq (k : P.zeroLevi.maximalCompact) :
    (Q.mixedCharacter P δ k : ℂ) = (γ.compactCharacter (h.compactCartanEquiv k) : ℂ) *
      LinearMap.det (Q.compactNilAction (P.zeroLeviCompactMap k)) := by
  change LinearMap.det (Q.nilAction (P.zeroLeviCompactMap k)) * (δ k.val : ℂ) = _
  rw [Q.det_nilAction,h.compactCharacter_eq]
  ring

end VoganCharacterData.HasThetaStableData
end Langlands.RealReductive
