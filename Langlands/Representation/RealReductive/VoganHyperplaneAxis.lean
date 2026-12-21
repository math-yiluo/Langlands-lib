import Langlands.Representation.RealReductive.VoganHyperplaneAdjoint
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-! # Finite support for coinduction across a nonzero compact weight -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Archimedean.HarishChandraPair
open FiniteVectors
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v w
variable {K : Type u} [Group K] [TopologicalSpace K]
  {L M : Type v} [LieRing L] [LieAlgebra ℂ L] [LieRing M] [LieAlgebra ℂ M]
  {P : HarishChandraPair K L} {Q : HarishChandraPair K M}

theorem ModuleRep.tangent_stable (T : ModuleRep.{u,v,w} Q) {γ : ℝ → K} {z : M}
    (hz : Q.IsTangent γ z) (v x : T.Space) (hx : x ∈ orbitSpan T.groupAction v) :
    T.lieAction z x ∈ orbitSpan T.groupAction v := by
  by_contra hn
  obtain ⟨l,hl,hm⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
  have he : (fun t => l (T.groupAction (γ t) x)) = fun _ => 0 := by
    funext t
    have h : l (T.groupAction (γ t) x) ∈ (orbitSpan T.groupAction v).map l :=
      Submodule.mem_map_of_mem ((orbitSubrepresentation T.groupAction v).apply_mem_toSubmodule (γ t) hx)
    rw [hm] at h
    exact h
  have hd := T.isGKModule.2.2.1 γ z hz x l
  rw [he] at hd
  exact hl (hd.unique (hasDerivAt_const 0 0))

namespace Hyperplane
variable {i : P.RelativePairHom Q} {D : WeightDenominator Q} (h : Hyperplane i D)
  [FiniteDimensional ℂ M] (W : ModuleRep.{u,v,w} P)

/-- A tangent direction with nonzero complementary weight and scalar coefficient action. -/
def Separates (i : P.RelativePairHom Q) (D : WeightDenominator Q) : Prop :=
  ∃ (γ : ℝ → K) (x : L) (a c : ℂ), Q.IsTangent γ (i.lieHom x) ∧ c ≠ 0 ∧
    ⁅D.Y,i.lieHom x⁆ = c • D.Y ∧ ∀ w, W.lieAction x w = a • w

theorem power_apply (n m : ℕ) (f : (h.coinduced W).Space) :
    (((h.coinduced W).lieAction D.Y ^ n) f).val m = f.val (m+n) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => rw [pow_succ,Module.End.mul_apply,ih,h.apply_Y]; rfl

variable [FiniteDimensional ℂ W.Space]

/-- The sequence concentrated at one index. -/
def axis (n : ℕ) : W.Space →ₗ[ℂ] (h.coinduced W).Space := by
  classical
  let j : W.Space →ₗ[ℂ] (ℕ → W.Space) := LinearMap.single ℂ (fun _ : ℕ => W.Space) n
  refine j.codRestrict (space D W) fun x => ?_
  change FiniteDimensional ℂ (orbitSpan (seqGroup D W) (j x))
  apply Submodule.finiteDimensional_of_le (S₂ := LinearMap.range j)
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨k,rfl⟩
  refine ⟨D.χ k ^ n • W.groupAction k x,?_⟩
  funext m
  change (Pi.single n (D.χ k ^ n • W.groupAction k x) : ℕ → W.Space) m =
    D.χ k ^ m • W.groupAction k ((Pi.single n x : ℕ → W.Space) m)
  by_cases e : m = n
  · subst m; rw [Pi.single_eq_same,Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne e,Pi.single_eq_of_ne e,map_zero,smul_zero]

theorem axis_apply (n : ℕ) (x : W.Space) : (h.axis W n x).val n = x :=
  by change (Pi.single n x : ℕ → W.Space) n = x; rw [Pi.single_eq_same]

theorem axis_other {m n : ℕ} (e : m ≠ n) (x : W.Space) : (h.axis W n x).val m = 0 :=
  by change (Pi.single n x : ℕ → W.Space) m = 0; rw [Pi.single_eq_of_ne e]

theorem counit_axis (x : W.Space) : h.counit W (h.axis W 0 x) = x := h.axis_apply W 0 x

theorem finite_support (hs : Separates W i D) (f : (h.coinduced W).Space) :
    Set.Finite {n | f.val n ≠ 0} := by
  obtain ⟨γ,x,a,c,ht,hc,he,hw⟩ := hs
  let T := h.coinduced W
  let U := orbitSpan T.groupAction f
  let : FiniteDimensional ℂ U := T.isGKModule.1 f
  let A := (T.lieAction (i.lieHom x)).restrict (T.tangent_stable ht f)
  let B : Module.End ℂ (U →ₗ[ℂ] W.Space) := (LinearMap.llcomp ℂ U U W.Space).flip A
  let μ (n : ℕ) := a + (n : ℂ)*c
  have hi : Function.Injective μ := by
    intro n m e
    exact_mod_cast (mul_right_cancel₀ hc (add_left_cancel e) : (n : ℂ) = (m : ℂ))
  refine (B.finite_hasEigenvalue.preimage hi.injOn).subset ?_
  intro n hn
  let p : U →ₗ[ℂ] W.Space := (LinearMap.proj n).comp ((space D W).subtype.comp U.subtype)
  apply Module.End.hasEigenvalue_of_hasEigenvector (x := p)
  refine ⟨Module.End.mem_eigenspace_iff.mpr ?_,?_⟩
  · apply LinearMap.ext
    intro y
    change h.act W (i.lieHom x) y.val.val n = (a + (n : ℂ)*c) • y.val.val n
    rw [h.act_weight W x he,hw,add_smul]
  · intro e
    exact hn (DFunLike.congr_fun e ⟨f,self_mem_orbitSpan T.groupAction f⟩)

theorem killed_by_power (hs : Separates W i D) (f : (h.coinduced W).Space) :
    ∃ n : ℕ, ((h.coinduced W).lieAction D.Y ^ n) f = 0 := by
  obtain ⟨n,hn⟩ := (h.finite_support W hs f).bddAbove
  refine ⟨n+1,Subtype.ext ?_⟩
  funext m
  rw [h.power_apply]
  by_contra he
  have e : m + (n+1) ≤ n := hn he
  omega

end Hyperplane
end Langlands.Archimedean.HarishChandraPair
