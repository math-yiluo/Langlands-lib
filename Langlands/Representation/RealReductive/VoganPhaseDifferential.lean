import Langlands.Representation.RealReductive.VoganMatchedOrbit
import Langlands.Representation.RealReductive.VoganLiePhase

/-! # Differential comparison of fine labels under an integral phase -/

noncomputable section
set_option autoImplicit false
open scoped Real TensorProduct
namespace Langlands.RealReductive
open private VoganCompactType.span_compactTmul from Langlands.Representation.RealReductive.VoganCompactQuotients
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v w w'
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}

namespace ParabolicPair.IntegralDirection
variable {P : ParabolicPair R} (H : P.IntegralDirection) (hR : R.IsInnerType) (hp : P.IsMinimal)
  {α : Module.Dual ℝ P.splitPart}

/-- The sign on the generator and the orientation of the quarter turn agree. -/
theorem twist_pair (ha : P.IsRoot α) (D : VoganRealRootTriple P α) :
    let X := R.compactTmul 1 D.compactGenerator
    (H.compactLieTwist hp X = X ∧ H.normalizerTwist hR hp D.reflection = D.reflection) ∨
    (H.compactLieTwist hp X = -X ∧ H.normalizerTwist hR hp D.reflection = D.reflection⁻¹) := by
  intro X
  obtain ⟨n,hn⟩ := H.integral ha
  have hs : H.compactLieTwist hp X = (-1 : ℂ)^n • X := Subtype.ext (H.lieTwist_generator D n hn)
  have hsq : (D.reflection ^ 2) ^ 2 = 1 := by
    apply Subtype.ext
    apply Subtype.ext
    change ((D.reflection.val : G)^2)^2 = 1
    rw [D.reflection_sq,← Subgroup.coe_pow,D.sign_sq,Subgroup.coe_one]
  have hz (m : ℤ) : (D.reflection^2)^(2*m : ℤ) = 1 := by
    rw [zpow_mul,show (D.reflection^2)^(2 : ℤ) = 1 by norm_cast,one_zpow]
  rw [hs,H.normalizerTwist_reflection hR hp D n hn]
  rcases Int.even_or_odd n with he|ho
  · left
    rw [he.neg_one_zpow,one_smul]
    obtain ⟨m,rfl⟩ := he
    rw [← two_mul,hz,one_mul]; exact ⟨rfl,rfl⟩
  · right
    rw [ho.neg_one_zpow,neg_one_smul]
    obtain ⟨m,rfl⟩ := ho
    rw [zpow_add,hz,one_mul,zpow_one]
    refine ⟨rfl,eq_inv_of_mul_eq_one_left ?_⟩
    rw [mul_assoc,← sq,← sq,hsq]

end ParabolicPair.IntegralDirection

namespace VoganCharacterData.IsFineCompactLabel.NormalizerComparison
variable {γ : VoganCharacterData R} {Q : VoganThetaParabolic R}
  {P : ParabolicPair Q.levi.group} {δ : P.zeroLeviSubgroup →* ℂˣ} {ν : P.ComplexDual}
  {μ : VoganCompactType.{u,v,w} Q.levi.group} {h : γ.IsFineCompactLabel Q P δ ν μ}
  {μ' : VoganCompactType.{u,v,w'} Q.levi.group} {h' : γ.IsFineCompactLabel Q P δ ν μ'}
  (C : h.NormalizerComparison h')
local notation "L" => Q.levi.group
local notation "K" => Q.levi.group.kAlgebra
local notation "ρ" => μ.module.groupAction
local notation "σ" => μ'.module.groupAction
local notation "dρ" => μ.module.lieAction
local notation "dσ" => μ'.module.lieAction
set_option quotPrecheck false in
local notation "hp" => h.1.1.isMinimal
set_option quotPrecheck false in
local notation "hL" => Q.levi_isInnerType (connectedRealPointsInnerType A G R γ.connectedRealPoints)
set_option quotPrecheck false in
local notation "t" => C.direction.normalizerTwist hL hp
set_option quotPrecheck false in
local notation "s" => C.direction.compactLieTwist hp

/-- The subalgebra of compact directions where the linear equivalence intertwines
infinitesimal actions after twisting. -/
def comparisonAlgebra : LieSubalgebra ℂ K where
  carrier := {X | ∀ z, C.equiv (dρ X z) = dσ (s X) (C.equiv z)}
  zero_mem' := by intro z; simp
  add_mem' := by
    intro X Y hX hY z
    simp only [map_add,LinearMap.add_apply,hX z,hY z]
  smul_mem' := by
    intro a X hX z
    simp only [map_smul,LinearMap.smul_apply,hX z]
  lie_mem' := by
    intro X Y hX hY z
    change ∀ z, C.equiv (dρ X z) = dσ (s X) (C.equiv z) at hX
    change ∀ z, C.equiv (dρ Y z) = dσ (s Y) (C.equiv z) at hY
    simp only [LieEquiv.map_lie,LieHom.map_lie,LieRing.of_associative_ring_bracket,
      LinearMap.sub_apply,Module.End.mul_apply,map_sub,hX,hY]

theorem zeroWeight_mem (Y : (L).realKAlgebra) (hy : ((Y : (L).lieAlgebra) : A) ∈ P.rootSpace 0) :
    (L).compactTmul 1 Y ∈ C.comparisonAlgebra := by
  have hf : s ((L).compactTmul 1 Y) = (L).compactTmul 1 Y :=
    Subtype.ext (C.direction.lieTwist_zeroWeight hy)
  intro z
  rw [hf]
  have he (a : ℝ) : C.equiv (ρ ((L).maximalCompactOneParameter Y.property a) z) =
      σ ((L).maximalCompactOneParameter Y.property a) (C.equiv z) := by
    let m := P.zeroWeightPath hp Y hy a
    have e := C.action (P.zeroLeviNormalizer hp m) z
    rw [C.direction.normalizerTwist_fixed hL hp (k := P.zeroLeviNormalizer hp m) m.property] at e
    exact e
  rw [← sub_eq_zero,← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro l
  rw [map_sub,sub_eq_zero]
  have hd := μ.hasDerivAt_compactCoefficient Y z (l.comp C.equiv.toLinearMap) 0
  have hd' := μ'.hasDerivAt_compactCoefficient Y (C.equiv z) l 0
  simp only [((L).isPairTangent_maximalCompactOneParameter Y.property).1,map_one,
    Module.End.one_apply,LinearMap.comp_apply,LinearEquiv.coe_coe,he] at hd hd'
  exact hd.unique hd'

set_option maxHeartbeats 500000 in
theorem reduced_mem (Y : (L).realKAlgebra) (hy : Y ∈ P.reducedGenerators) :
    (L).compactTmul 1 Y ∈ C.comparisonAlgebra := by
  obtain ⟨α,ha,D,rfl⟩ := hy
  have hi : (L).maximalCompactOneParameter D.compactGenerator.property (-π / 2) = D.reflection.val⁻¹ := by
    apply Subtype.ext
    change (L).exp ((-π / 2) • (D.compactGenerator : (L).lieAlgebra)) =
      ((L).exp ((π / 2) • (D.compactGenerator : (L).lieAlgebra)))⁻¹
    rw [neg_div,neg_smul,(L).exp_neg]
  have hq := h.1.generator_quarter_turn ha D
  have hr := h'.1.generator_quarter_turn ha D
  rw [hi] at hq hr
  change _ = (2 : ℂ)⁻¹ • (ρ D.reflection - ρ (D.reflection⁻¹).val) at hq
  change _ = (2 : ℂ)⁻¹ • (σ D.reflection - σ (D.reflection⁻¹).val) at hr
  intro z
  change C.equiv (μ.compactDifferential D.compactGenerator z) = _
  rw [hq,LinearMap.smul_apply,LinearMap.sub_apply,map_smul,map_sub,C.action D.reflection,C.action D.reflection⁻¹,map_inv]
  unfold VoganCompactType.compactDifferential at hr
  rcases C.direction.twist_pair hL hp ha.1 D with ⟨he,hk⟩|⟨he,hk⟩
  · rw [hk,he,hr,LinearMap.smul_apply,LinearMap.sub_apply]
  · rw [hk,inv_inv,he,map_neg,LinearMap.neg_apply,
      hr,LinearMap.smul_apply,LinearMap.sub_apply,← smul_neg,neg_sub]

theorem real_mem (X : (L).realKAlgebra) : (L).compactTmul 1 X ∈ C.comparisonAlgebra := by
  have hs : X ∈ Submodule.span ℝ P.compactGenerators := by rw [P.span_compactGenerators hp]; trivial
  induction hs using Submodule.span_induction with
  | mem Y hY =>
    rcases hY with hz|hy|⟨U,hu,V,hv,rfl⟩
    · exact C.zeroWeight_mem Y hz
    · exact C.reduced_mem Y hy
    · have he : (L).compactTmul 1 ⁅U,V⁆ = ⁅(L).compactTmul 1 U,(L).compactTmul 1 V⁆ := by
        apply Subtype.ext
        change (1 : ℂ) ⊗ₜ[ℝ] ⁅U.val,V.val⁆ = ⁅(1 : ℂ) ⊗ₜ[ℝ] U.val,(1 : ℂ) ⊗ₜ[ℝ] V.val⁆
        rw [LieAlgebra.ExtendScalars.bracket_tmul,one_mul]
      rw [he]
      exact C.comparisonAlgebra.lie_mem (C.reduced_mem _ hu) (C.reduced_mem _ hv)
  | zero =>
    have he : (L).compactTmul 1 0 = 0 := Subtype.ext (TensorProduct.tmul_zero _ _)
    rw [he]; exact C.comparisonAlgebra.zero_mem
  | add U V _ _ hu hv =>
    have he : (L).compactTmul 1 (U + V) = (L).compactTmul 1 U + (L).compactTmul 1 V :=
      Subtype.ext (TensorProduct.tmul_add _ U.val V.val)
    rw [he]; exact C.comparisonAlgebra.add_mem hu hv
  | smul a U _ hu =>
    have he : (L).compactTmul 1 (a • U) = (a : ℂ) • (L).compactTmul 1 U := by
      apply Subtype.ext
      change (1 : ℂ) ⊗ₜ[ℝ] (a • U.val) = (a : ℂ) • ((1 : ℂ) ⊗ₜ[ℝ] U.val)
      rw [Complex.coe_smul,TensorProduct.tmul_smul]; rfl
    rw [he]; exact C.comparisonAlgebra.smul_mem _ hu

theorem comparisonAlgebra_eq_top : C.comparisonAlgebra = ⊤ := by
  apply top_unique
  intro X _
  change X ∈ C.comparisonAlgebra.toSubmodule
  have hle : Submodule.span ℂ (Set.range ((L).compactTmul 1)) ≤ C.comparisonAlgebra.toSubmodule := by
    apply Submodule.span_le.mpr
    rintro _ ⟨Y,rfl⟩
    exact C.real_mem Y
  rw [VoganCompactType.span_compactTmul] at hle
  exact hle Submodule.mem_top

/-- The twisted equivalence on the normalizer intertwines the compact Lie algebra actions. -/
theorem lie (X : K) (z : μ.module.Space) : C.equiv (dρ X z) = dσ (s X) (C.equiv z) := by
  have hm : X ∈ C.comparisonAlgebra := by rw [C.comparisonAlgebra_eq_top]; trivial
  exact hm z

end VoganCharacterData.IsFineCompactLabel.NormalizerComparison
end Langlands.RealReductive
