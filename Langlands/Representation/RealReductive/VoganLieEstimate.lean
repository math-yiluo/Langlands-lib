import Langlands.Representation.RealReductive.VoganLieTransport
import Langlands.Representation.RealReductive.VoganLieDirections
import Langlands.Representation.RealReductive.VoganLieTop

/-! # An eigenvalue bound on a nonzero invariant subspace -/

noncomputable section
set_option autoImplicit false
namespace Langlands.RealReductive.VoganLieResolution
open Langlands.Algebra.HarishChandra LieAlgebra UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
universe k r q u v i
variable {Q : Type q} [LieRing Q] [LieAlgebra ℂ Q] {L : Type u} [LieRing L] [LieAlgebra ℂ L]
  {H : LieSubalgebra ℂ Q} {j : Q →ₗ⁅ℂ⁆ L} {B : WeightBasis H} {J : Type i} [Fintype J]
  {S : SymmetricWeightBasis j B J} {Y : H} {μ : Module.Dual ℂ H}
  {V : Type v} [AddCommGroup V] [Module ℂ V] {τ : Q →ₗ⁅ℂ⁆ Module.End ℂ V}

/-- On the given subspace, the real parts of eigenvalues at each real
adjoint grading in the ambient derived algebra are bounded by the ambient
positive half sum minus twice the smaller positive half sum. -/
def HasGradingBound (j : Q →ₗ⁅ℂ⁆ L) (τ : Q →ₗ⁅ℂ⁆ Module.End ℂ V) (D : Submodule ℂ V) : Prop :=
  ∀ (x : Q), j x ∈ derivedSeries ℂ L 1 →
    ∀ {I : Type k} [Fintype I] {b : Module.Basis I ℂ Q} {d : I → ℝ}, IsRealAdBasis x b d →
    ∀ {T : Type r} [Fintype T] {c : Module.Basis T ℂ L} {f : T → ℝ}, IsRealAdBasis (j x) c f →
    ∀ v ∈ D, v ≠ 0 → ∀ z : ℂ, τ x v = z • v → z.re ≤ halfPositiveSum f - 2 * halfPositiveSum d

theorem IsRealAdBasis.half_eq {x : Q} {I : Type k} [Fintype I]
    {b : Module.Basis I ℂ Q} {d : I → ℝ} (h : IsRealAdBasis x b d)
    {T : Type r} [Fintype T] {c : Module.Basis T ℂ Q} {f : T → ℝ} (h' : IsRealAdBasis x c f) :
    halfPositiveSum d = halfPositiveSum f := by
  have hs := congrArg Complex.re (h.sum_eq h' (fun z => (max z 0 : ℝ)))
  simp only [Complex.re_sum,Complex.ofReal_re] at hs
  rw [halfPositiveSum,halfPositiveSum,hs]

variable [FiniteDimensional ℂ Q] [FiniteDimensional ℂ L]
namespace SymmetricWeightBasis

private theorem ShiftBound.compare (hs : S.ShiftBound Y μ)
    {K : LieSubalgebra ℂ Q} (hK : IsSplitCartan K) (X : K) (Λ : Module.Dual ℂ K)
    (hp : highestWeightParameterCharacter hK Λ =
      highestWeightParameterCharacter S.split (μ + B.rho Y)) (hd : j X ∈ derivedSeries ℂ L 1)
    {I : Type k} [Fintype I] {b : Module.Basis I ℂ Q} {d : I → ℝ} (hq : IsRealAdBasis (X : Q) b d)
    {T : Type r} [Fintype T] {c : Module.Basis T ℂ L} {f : T → ℝ} (hl : IsRealAdBasis (j X) c f) :
    (Λ X).re ≤ halfPositiveSum f - halfPositiveSum d := by
  obtain ⟨t,e,he,ht,hb⟩ := exists_transportsBases.{u} hK S.split _ _ hp
  obtain ⟨hr,c',hc'⟩ := hb.real_basis j S.b S.weight S.eigen hl
  have hg := hs (t X) ⟨hb.derived j hd,hr⟩
  have hq' : IsRealAdBasis (X : Q) (B.b.map e.symm.toLinearEquiv)
      (fun a => (B.w a (t X)).re) := by
    intro a
    apply e.injective
    change e ⁅(X : Q),e.symm (B.b a)⁆ = e (((B.w a (t X)).re : ℂ) • e.symm (B.b a))
    rw [LieEquiv.map_lie,he,map_smul]
    rw [e.apply_symm_apply,show ((B.w a (t X)).re : ℂ) = B.w a (t X) from
      Complex.ext rfl (hr (.inl a)).symm]
    exact (LieModule.mem_weightSpace _ _).mp (B.mem a) (t X)
  rw [← ht,hq.half_eq hq',hl.half_eq hc']
  unfold halfPositiveSum at hg ⊢
  rw [Fintype.sum_sum_type]
  simp only [weight,Sum.elim_inl,Sum.elim_inr]
  linarith

/-- The bound on one parameter gives the grading estimate on the entire
central eigenspace, even for gradings outside the initial Cartan. -/
theorem ShiftBound.central (hs : S.ShiftBound Y μ) (hl : LocallyFinite τ) :
    HasGradingBound.{k,r} j τ
      (centralSpace τ (highestWeightParameterCharacter S.split (μ + B.rho Y))) := by
  intro x hd I _ b d hq T _ c f hL v hz hv z he
  let _ := S.split.hasCentralRadical
  obtain ⟨K,X,B',hK,rfl,hr⟩ := hq.exists_cartan
  obtain ⟨Y',hy,hpos,hρ⟩ := hr.exists_regular hK
  have hdom (a) (ha : 0 < (B'.w a Y').re) : 0 ≤ (B'.w a X).re := by
    by_contra! hn
    obtain ⟨a',ha'⟩ := B'.exists_neg hK a (B'.ne_zero_of_re_ne_zero ha.ne')
    have h := hpos a' (by rw [ha',LinearMap.neg_apply,Complex.neg_re]; exact neg_pos.mpr hn)
    rw [ha',LinearMap.neg_apply,Complex.neg_re] at h
    exact ha.not_ge (neg_pos.mp h).le
  obtain ⟨ν,hν,hp⟩ := central_eigenvalue_le hl hK hy B' hdom hz hv he
  have hc := hs.compare hK X _ hp hd hq hL
  rw [LinearMap.add_apply,Complex.add_re,hρ,hr.half_sum hq] at hc
  unfold halfPositiveSum at hc ⊢
  linarith

section Inner
variable {W : Type v} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [Nontrivial W]
  {π : L →ₗ⁅ℂ⁆ Module.End ℂ W} (S : SymmetricWeightBasis j B J)
  (F : UnitaryForm (π.comp j))
include S

/-- A nonzero invariant subspace satisfying the grading estimate for the
restriction to the smaller Lie algebra. -/
theorem exists_gradingBound [HasCentralRadical ℂ L] (hi : Function.Injective j)
    (hr : IsRealRegular H Y) (hb : ∀ t : H, F.bar t ∈ H) (hy : F.bar Y = -Y.val)
    (hl : LocallyFinite (π.comp j))
    {K : LieSubalgebra ℂ L} {ν : Module.Dual ℂ K}
    {ψ : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ L) →ₐ[ℂ] ℂ}
    (hK : IsSplitCartan K) (hν : IsHarishChandraParameter K ν ψ) (him : ImaginaryOnDerived ν)
    (hs : ∀ (z : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ L)) (v : W),
      lift ℂ π z.val v = ψ z • v) :
    ∃ D : Submodule ℂ W, D ≠ ⊥ ∧ (∀ x : Q, ∀ v ∈ D, π (j x) v ∈ D) ∧
      HasGradingBound.{k,r} j (π.comp j) D := by
  obtain ⟨μ,⟨v,hv⟩,hμ⟩ := S.exists_shiftBound F hi hr hb hy hl hK hν him hs
  refine ⟨_,?_,fun x _ hw => centralSpace_stable _ hw x,hμ.central hl⟩
  intro he
  have h := hv.mem_centralSpace S.split hr B
  rw [he] at h
  exact hv.1 h

end Inner
end SymmetricWeightBasis
end Langlands.RealReductive.VoganLieResolution
