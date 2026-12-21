import Langlands.Representation.RealReductive.VoganHyperplaneAxis
import Langlands.Representation.RealReductive.VoganPolarizationShift
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! # Weight denominators and local nilpotence in compact directions -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Archimedean.HarishChandraPair
open FiniteVectors
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v u' v' w
variable {K : Type u} [Group K] [TopologicalSpace K]
  {L : Type v} [LieRing L] [LieAlgebra ℂ L] {P : HarishChandraPair K L}
  {K' : Type u'} [Group K'] [TopologicalSpace K']
  {M : Type v'} [LieRing M] [LieAlgebra ℂ M] {Q : HarishChandraPair K' M}

namespace WeightDenominator

theorem nilpotent_of_weight {E : Type w} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    {H Y : Module.End ℂ E} {c : ℂ} (hc : c ≠ 0) (he : ⁅H,Y⁆ = c • Y) : IsNilpotent Y := by
  let A := LieAlgebra.ad ℂ (Module.End ℂ E) H
  have hw (n : ℕ) : A (Y^n) = ((n : ℂ)*c) • (Y^n) := by
    change H * Y^n - Y^n * H = _
    change H * Y - Y * H = _ at he
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ,← mul_assoc,mul_assoc (Y^n) Y H,
        ← sub_add_sub_cancel (H*Y^n*Y) (Y^n*H*Y) (Y^n*(Y*H)),← sub_mul,
        mul_assoc (Y^n) H Y,← mul_sub,ih,he,smul_mul_assoc,mul_smul_comm,
        Nat.cast_succ,add_mul,one_mul,add_smul]
  have hi : Function.Injective (fun n : ℕ => (n : ℂ)*c) := by
    intro n m hm
    exact_mod_cast (mul_right_cancel₀ hc hm : (n : ℂ) = (m : ℂ))
  obtain ⟨n,hn⟩ := (A.finite_hasEigenvalue.preimage hi.injOn).exists_notMem
  refine ⟨n,?_⟩
  by_contra hnz
  exact hn (Module.End.hasEigenvalue_of_hasEigenvector (x := Y^n)
    ⟨Module.End.mem_eigenspace_iff.mpr (hw n),hnz⟩)

theorem nilpotent_ad [FiniteDimensional ℂ L] {H Y : L} {c : ℂ} (hc : c ≠ 0)
    (he : ⁅H,Y⁆ = c • Y) : IsNilpotent (LieAlgebra.ad ℂ L Y) := by
  apply nilpotent_of_weight (H := LieAlgebra.ad ℂ L H) hc
  rw [← LieHom.map_lie,he,map_smul]

private theorem compact_stable (hQ : Q.IsCompatible) (T : ModuleRep.{u',v',w} Q)
    {X : M} (hx : X ∈ Q.kAlgebra) (v x : T.Space) (hv : x ∈ orbitSpan T.groupAction v) :
    T.lieAction X x ∈ orbitSpan T.groupAction v := by
  have hs := hQ.kAlgebra_le_span_tangent X hx
  clear hx
  induction hs using Submodule.span_induction with
  | mem a ha => obtain ⟨γ,hγ⟩ := ha; exact T.tangent_stable hγ v x hv
  | zero => rw [map_zero,LinearMap.zero_apply]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [map_add,LinearMap.add_apply]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha => rw [map_smul,LinearMap.smul_apply]; exact Submodule.smul_mem _ c ha

theorem nilOnTests_of_compact {D : WeightDenominator P} {s : P.RelativePairHom Q}
    (hQ : Q.IsCompatible) (hY : s.lieHom D.Y ∈ Q.kAlgebra) {H : M} (hH : H ∈ Q.kAlgebra)
    {c : ℂ} (hc : c ≠ 0) (he : ⁅H,s.lieHom D.Y⁆ = c • s.lieHom D.Y) :
    D.NilOnTests.{u,v,u',v',w} s := by
  intro T v
  let U := orbitSpan T.groupAction v
  let : FiniteDimensional ℂ U := T.isGKModule.1 v
  let A : Module.End ℂ U := (T.lieAction H).restrict (compact_stable hQ T hH v)
  let B : Module.End ℂ U := (T.lieAction (s.lieHom D.Y)).restrict (compact_stable hQ T hY v)
  have hw : ⁅A,B⁆ = c • B := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    have h := congrArg (fun f : Module.End ℂ T.Space => f x.val) (T.lieAction.map_lie H (s.lieHom D.Y))
    rw [he,map_smul] at h
    exact h.symm
  obtain ⟨n,hn⟩ := nilpotent_of_weight hc hw
  refine ⟨n,?_⟩
  unfold B at hn
  rw [Module.End.pow_restrict] at hn
  exact congrArg Subtype.val (DFunLike.congr_fun hn ⟨v,self_mem_orbitSpan T.groupAction v⟩)

variable {s : P.RelativePairHom Q} {Y : L} {χ : K →* ℂ}

theorem tangent_of_scale (hs : s.IsGeometric) (hi : Function.Injective s.lieHom)
    (hk : Function.Injective s.groupHom) (hQ : Q.IsCompatible) (hy : Y ≠ 0)
    (hχ : ∀ k, χ k • P.ad k Y = Y) (γ : ℝ → K) (a : L) (ha : P.IsTangent γ a) :
    γ 0 = 1 ∧ ∃ c : ℂ, ⁅Y,a⁆ = c • Y ∧ HasDerivAt (fun t => χ (γ t)) c 0 := by
  have ht := hs.2 γ a ha
  have e : γ 0 = 1 := hk ((hQ.tangent_zero _ _ ht).trans (map_one s.groupHom).symm)
  have hn : s.lieHom Y ≠ 0 := fun h => hy (hi (h.trans (map_zero s.lieHom).symm))
  obtain ⟨p,hp⟩ := Module.Projective.exists_dual_eq_one ℂ hn
  have hw (k : K) : Q.ad (s.groupHom k) (s.lieHom Y) = (χ k)⁻¹ • s.lieHom Y := by
    have h : χ k ≠ 0 := isUnit_iff_ne_zero.mp ((Group.isUnit k).map χ)
    rw [← s.map_ad,← map_smul,← (eq_inv_smul_iff₀ h).mpr (hχ k)]
  have hd (l : M →ₗ[ℂ] ℂ) : HasDerivAt (fun t => (χ (γ t))⁻¹ * l (s.lieHom Y))
      (l ⁅s.lieHom a,s.lieHom Y⁆) 0 := by
    simpa only [hw,map_smul,smul_eq_mul] using hQ.hasDerivAt_ad _ _ ht (s.lieHom Y) l
  have hd' : HasDerivAt (fun t => (χ (γ t))⁻¹) (p ⁅s.lieHom a,s.lieHom Y⁆) 0 := by
    simpa only [hp,mul_one] using hd p
  refine ⟨e,-p ⁅s.lieHom a,s.lieHom Y⁆,?_,?_⟩
  · apply hi
    rw [LieHom.map_lie,← lie_skew (s.lieHom Y) (s.lieHom a),map_smul,neg_smul,neg_inj,← sub_eq_zero,
      ← Module.forall_dual_apply_eq_zero_iff ℂ]
    intro l
    rw [map_sub,map_smul,smul_eq_mul,sub_eq_zero]
    exact (hd l).unique (hd'.mul_const _)
  · have hz : (χ (γ 0))⁻¹ ≠ 0 := by rw [e,map_one,inv_one]; exact one_ne_zero
    simpa only [Pi.inv_def,inv_inv,e,map_one,inv_one,one_pow,div_one] using hd'.inv hz

/-- A weight line with known inverse character supplies a denominator by embedding
in a compatible pair. -/
def ofWeight [FiniteDimensional ℂ L] (hs : s.IsGeometric) (hi : Function.Injective s.lieHom)
    (hk : Function.Injective s.groupHom) (hQ : Q.IsCompatible) (hy : Y ≠ 0)
    (hχ : ∀ k, χ k • P.ad k Y = Y) (hcont : Continuous χ) {H : L} {c : ℂ}
    (hc : c ≠ 0) (he : ⁅H,Y⁆ = c • Y) : WeightDenominator P where
  Y := Y
  nilpotent := nilpotent_ad hc he
  χ := χ
  scale := hχ
  continuous := hcont
  tangent := tangent_of_scale hs hi hk hQ hy hχ

end WeightDenominator
end Langlands.Archimedean.HarishChandraPair
