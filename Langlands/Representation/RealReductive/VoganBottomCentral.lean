import Langlands.Representation.RealReductive.VoganBottomSpectrum
import Langlands.Representation.RealReductive.VoganGeometryTrace
import Langlands.Representation.RealReductive.InnerTypeLieCenterProof

/-! # The inducing differential on central compact directions -/

noncomputable section
set_option autoImplicit false
namespace Langlands.RealReductive
open RealReductiveGroup LieAlgebra
open scoped TensorProduct
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}

namespace VoganCompactType
variable (μ : VoganCompactType.{u,v,w} R) (X : R.realKAlgebra)
local notation "g" => R.maximalCompactOneParameter X.property
local notation "ρ" => μ.module.groupAction

theorem differential_of_exponential {x : μ.module.Space} {a : ℂ}
    (he : ∀ t : ℝ, ρ (g t) x = Complex.exp ((t : ℂ) * a) • x) :
    μ.compactDifferential X x = a • x := by
  rw [← sub_eq_zero,← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro l
  have hd := μ.hasDerivAt_compactCoefficient X x l 0
  have ha := (((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const a).cexp).mul_const (l x)
  have h0 : g 0 = 1 := (R.isPairTangent_maximalCompactOneParameter X.property).1
  simp only [he,map_smul,smul_eq_mul] at hd
  rw [h0,map_one,Module.End.one_apply] at hd
  rw [map_sub,sub_eq_zero,map_smul,smul_eq_mul]
  simpa using hd.unique ha

theorem central_scalar (hi : R.IsInnerType) (hc : X.val ∈ center ℝ R.lieAlgebra)
    {x : μ.module.Space} (hx : x ≠ 0) {a : ℂ} (he : μ.compactDifferential X x = a • x) :
    ∀ v, μ.compactDifferential X v = a • v := by
  let W := (μ.compactDifferential X).eigenspace a
  have hn : W ≠ ⊥ := by
    intro h
    have hm : x ∈ W := Module.End.mem_eigenspace_iff.mpr he
    rw [h] at hm
    exact hx hm
  have ht : W = ⊤ := by
    refine (μ.group_irreducible W ?_).resolve_left hn
    intro k v hv
    have hk : R.compactPair.ad k (R.compactTmul 1 X) = R.compactTmul 1 X := by
      apply Subtype.ext
      change (1 : ℂ) ⊗ₜ[ℝ] R.adjoint (k : G) X.val = (1 : ℂ) ⊗ₜ[ℝ] X.val
      rw [innerTypeLieCenter A G R hi _ _ hc]
    have h := μ.module.isGKModule.2.2.2 k (R.compactTmul 1 X) v
    have he' : μ.module.lieAction (R.compactTmul 1 X) v = a • v := Module.End.mem_eigenspace_iff.mp hv
    rw [hk,he',map_smul] at h
    exact Module.End.mem_eigenspace_iff.mpr h.symm
  exact fun v => Module.End.mem_eigenspace_iff.mp (show v ∈ W by rw [ht]; trivial)
end VoganCompactType

namespace VoganCharacterData
variable {γ : VoganCharacterData R} {Q : VoganThetaParabolic R} {P : ParabolicPair Q.levi.group}
  {δ : P.zeroLeviSubgroup →* ℂˣ} {ν : P.ComplexDual} {μ : VoganCompactType.{u,v,w} Q.levi.group}
local notation "L" => Q.levi.group
local notation "Z" => (γ.compactGradingPoint : R.complexLieAlgebra)

/-- The trace functional of the grading point minus half the nilradical trace. -/
def leviScalar (γ : VoganCharacterData R) (Q : VoganThetaParabolic R) :
    Module.Dual ℂ Q.levi.group.complexLieAlgebra :=
  (R.complexTraceForm γ.compactGradingPoint).comp Q.levi.complexInclusion.toLinearMap -
    (2 : ℂ)⁻¹ • (LinearMap.trace ℂ _).comp Q.nilradicalAd.toLinearMap

theorem leviScalar_eq (h : Q.HasRootGeometry γ.cartan γ.weight) (X : (L).realKAlgebra)
    (hy : Q.levi.lieInclusion X.val ∈ γ.cartan.compactLie) :
    γ.leviScalar Q ((1 : ℂ) ⊗ₜ[ℝ] X.val) = (γ.weight - γ.cartan.rhoParabolic γ.weight)
      (γ.cartan.ofReal ⟨Q.levi.lieInclusion X.val,hy.1⟩) := by
  let Y : γ.cartan.compactLie := ⟨_,hy⟩
  have ht := h.trace_levi ((1 : ℂ) ⊗ₜ[ℝ] X.val) (γ.cartan.ofReal ⟨Y,Y.2.1⟩) rfl
  rw [Q.nilDifferential_levi] at ht
  change R.complexTraceForm (Complex.I ⊗ₜ[ℝ] (γ.cartan.compactDual γ.weight : R.lieAlgebra))
    ((1 : ℂ) ⊗ₜ[ℝ] Y.val) - (2 : ℂ)⁻¹ * LinearMap.trace ℂ _ (Q.nilradicalAd _) = _
  rw [ht,← mul_assoc,inv_mul_cancel₀ (two_ne_zero' ℂ),one_mul,LinearMap.sub_apply,
    R.complexTraceForm_tmul,mul_one,γ.cartan.trace_compactDual γ.weight Y]
  congr 1
  rw [Complex.real_smul]
  apply Complex.ext <;> simp [γ.weight_compact_re Y,Y]

theorem leviScalar_derived (h : Q.HasRootGeometry γ.cartan γ.weight)
    {X : (L).complexLieAlgebra} (hx : X ∈ derivedSeries ℂ (L).complexLieAlgebra 1) :
    γ.leviScalar Q X = 0 := by
  have hle : (derivedSeries ℂ (L).complexLieAlgebra 1).toSubmodule ≤
      LinearMap.ker (γ.leviScalar Q) := by
    change (⁅(⊤ : LieIdeal ℂ (L).complexLieAlgebra), (⊤ : LieIdeal ℂ (L).complexLieAlgebra)⁆).toSubmodule ≤ _
    rw [LieSubmodule.lieIdeal_oper_eq_linear_span',Submodule.span_le]
    rintro _ ⟨Y,-,W,-,rfl⟩
    have hy : ⁅Z,Q.levi.complexInclusion Y⁆ = 0 := by
      change ad ℂ R.complexLieAlgebra (Z) (Q.levi.complexInclusion Y) = 0
      rw [← LinearMap.mem_ker]
      rw [← h.levi_eq_ker]
      exact ⟨Y,rfl⟩
    change R.complexTraceForm (Z) (Q.levi.complexInclusion ⁅Y,W⁆) -
      (2 : ℂ)⁻¹ * LinearMap.trace ℂ _ (Q.nilradicalAd ⁅Y,W⁆) = 0
    rw [LieHom.map_lie,← R.complexTraceForm_lie_cyclic,hy,map_zero,LinearMap.zero_apply,
      LieHom.map_lie,LieRing.of_associative_ring_bracket,map_sub,LinearMap.trace_mul_comm,
      sub_self,mul_zero,sub_zero]
  exact hle hx

theorem HasThetaStableData.central_mem_cartan (h : γ.HasThetaStableData Q P δ ν)
    (X : (L).realKAlgebra) (hc : X.val ∈ center ℝ (L).lieAlgebra) :
    Q.levi.lieInclusion X.val ∈ γ.cartan.compactLie := by
  refine ⟨?_,(Q.realCompactInclusion X).property⟩
  rw [← γ.cartan.thetaStable.1.self_normalizing]
  apply (γ.cartan.lie.mem_normalizer_iff _).mpr
  intro Y hy
  let y : (L).lieAlgebra := ⟨Y,h.2.1 Y hy⟩
  have hz : ⁅y,X.val⁆ = 0 := (LieModule.mem_maxTrivSubmodule ℝ _ _ _).mp hc y
  change ⁅Q.levi.lieInclusion X.val,Q.levi.lieInclusion y⁆ ∈ γ.cartan.lie
  rw [← LieHom.map_lie,← lie_skew,hz,neg_zero,map_zero]
  exact γ.cartan.lie.zero_mem

namespace IsFineCompactLabel
variable (hm : γ.IsFineCompactLabel Q P δ ν μ)
include hm

theorem central_differential (X : (L).realKAlgebra) (hc : X.val ∈ center ℝ (L).lieAlgebra) :
    ∀ x, μ.compactDifferential X x = γ.leviScalar Q ((1 : ℂ) ⊗ₜ[ℝ] X.val) • x := by
  have h := hm.1.1
  obtain ⟨v,hv,hv'⟩ := hm.2
  have hi := Q.levi_isInnerType (connectedRealPointsInnerType A G R γ.connectedRealPoints)
  apply μ.central_scalar X hi hc hv
  apply μ.differential_of_exponential
  intro t
  let Y : γ.cartan.compactLie := ⟨_,h.central_mem_cartan X hc⟩
  let k := (L).maximalCompactOneParameter X.property t
  let s := γ.cartan.compactExp (t • Y)
  have hk : (k.val : G) = s.val := congrArg Subtype.val (Q.compactInclusion_oneParameter X t)
  have hk' : k.val ∈ P.zeroLeviSubgroup := by
    have hs : s.val ∈ P.zeroLeviSubgroup.map (R.complexLieNormalizer Q.lie).subtype := by
      rw [h.2.2.2.2.1]; exact s.property
    obtain ⟨m,hm,he⟩ := hs
    exact (show m = k.val from Subtype.ext (he.trans hk.symm)) ▸ hm
  obtain ⟨χ,hχ,_,_,hdiff⟩ := h.2.2.2.2.2.2.2.2.2
  obtain ⟨_,he⟩ := hv' ⟨k.val,hk'⟩
  rw [hχ _ s hk,hdiff] at he
  rw [γ.leviScalar_eq h.1 X Y.property]
  exact he

theorem central_imaginary (X : (L).realKAlgebra) (hc : X.val ∈ center ℝ (L).lieAlgebra)
    (x : μ.module.Space) : μ.module.lieAction ((L).compactTmul Complex.I X) x =
      γ.leviScalar Q ((L).compactTmul Complex.I X).val • x := by
  have hi : (L).compactTmul Complex.I X = Complex.I • (L).compactTmul 1 X := by
    apply Subtype.ext
    change Complex.I ⊗ₜ[ℝ] X.val = Complex.I • ((1 : ℂ) ⊗ₜ[ℝ] X.val)
    rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one]
  rw [hi,map_smul,LinearMap.smul_apply]
  change Complex.I • μ.compactDifferential X x =
    γ.leviScalar Q (Complex.I • ((1 : ℂ) ⊗ₜ[ℝ] X.val)) • x
  rw [hm.central_differential X hc,map_smul,smul_eq_mul,mul_smul]
end IsFineCompactLabel
end VoganCharacterData
end Langlands.RealReductive
