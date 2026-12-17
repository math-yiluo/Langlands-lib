import Langlands.Representation.RealReductive.OrthogonalSumRestriction
import Langlands.Representation.RealReductive.IdentityComponentDiscreteSeriesConjugation

/-! # Counting full summands by conjugacy on a normal subgroup -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Langlands.Archimedean
open scoped InnerProductSpace
namespace Langlands.RealReductive.HilbertRepresentation
universe v w z i k l
variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {H : Subgroup G} [H.Normal] {π : HilbertRepresentation.{v,z} G}
  {σ τ : HilbertRepresentation.{v,w} H}

/-- The selected irreducible types of the normal subgroup lie in distinct
orbits under conjugation by the ambient group. -/
def PairwiseNonconjugate {ι : Type i} (δ : ι → HilbertRepresentation.{v,w} H) : Prop :=
  ∀ a b, a ≠ b → ∀ g : G, ¬ (δ a).IsEquivalent ((δ b).conjNormal g)

omit [IsTopologicalGroup G] [H.Normal] in
private theorem exists_nonzero_entry (hi : π.IsIrreducible)
    (A : σ.Space →L[ℂ] π.Space) (B : τ.Space →L[ℂ] π.Space) (ha : A ≠ 0) (hb : B ≠ 0) :
    ∃ g : G, B.adjoint.comp ((π.action g).comp A) ≠ 0 := by
  let U : Submodule ℂ π.Space := ⨅ g : G, (B.adjoint.comp (π.action g)).ker
  have hm (x : π.Space) : x ∈ U ↔ ∀ g : G, B.adjoint (π.action g x) = 0 := by
    unfold U
    rw [Submodule.mem_iInf]
    rfl
  have hc : IsClosed (U : Set π.Space) := by
    change IsClosed ((↑(⨅ g : G, (B.adjoint.comp (π.action g)).ker) : Set π.Space))
    rw [Submodule.coe_iInf]
    exact isClosed_iInter fun g => (B.adjoint.comp (π.action g)).isClosed_ker
  have hv (g : G) (x : π.Space) (hx : x ∈ U) : π.action g x ∈ U := by
    refine (hm _).mpr fun a => ?_
    change B.adjoint ((π.action a * π.action g) x) = 0
    rw [← map_mul]
    exact (hm _).mp hx (a * g)
  have hU : U = ⊥ := (hi.2 U hc hv).resolve_right fun he => by
    apply hb
    have hz : B.adjoint = 0 := by
      ext x
      simpa using (hm x).mp (he ▸ Submodule.mem_top) 1
    simpa using congrArg ContinuousLinearMap.adjoint hz
  by_contra! hn
  apply ha
  ext x
  have h : A x ∈ U := (hm _).mpr fun g => DFunLike.congr_fun (hn g) x
  exact (Submodule.mem_bot ℂ).mp (hU ▸ h)

/-- Two irreducible subgroup types seen by a single irreducible unitary
representation are conjugate. The occurrences may be arbitrary nonzero
bounded intertwiners. -/
theorem exists_equivalent_conjNormal_of_common_occurrence (hi : π.IsIrreducible)
    (hu : π.IsUnitary) (hσ : σ.IsIrreducible) (huσ : σ.IsUnitary)
    (hτ : τ.IsIrreducible) (huτ : τ.IsUnitary)
    (A : σ.Space →L[ℂ] π.Space) (B : τ.Space →L[ℂ] π.Space) (ha : A ≠ 0) (hb : B ≠ 0)
    (hA : ∀ (h : H) x, A (σ.action h x) = π.action h (A x))
    (hB : ∀ (h : H) x, B (τ.action h x) = π.action h (B x)) :
    ∃ g : G, σ.IsEquivalent (τ.conjNormal g) := by
  obtain ⟨g,hg⟩ := exists_nonzero_entry hi A B ha hb
  have hp : ∀ (h : H) x, B.adjoint (π.action h x) = τ.action h (B.adjoint x) :=
    adjoint_mem_boundedIntertwiners τ.action (π.restrict H).action huτ
      (fun h => hu h) ⟨B,hB⟩
  let T := B.adjoint.comp ((π.action g).comp A)
  have hT (h : H) (x : σ.Space) : T (σ.action h x) = (τ.conjNormal g).action h (T x) := by
    change B.adjoint (π.action g (A (σ.action h x))) =
      τ.action (MulAut.conjNormal g h) (B.adjoint (π.action g (A x)))
    rw [hA, ← hp]
    change B.adjoint ((π.action g * π.action h) (A x)) =
      B.adjoint ((π.action (g * (h : G) * g⁻¹) * π.action g) (A x))
    rw [← map_mul, ← map_mul, inv_mul_cancel_right]
  obtain ⟨e,he⟩ := exists_linearIsometryEquiv_of_nonzero_boundedIntertwiner σ.action
    (τ.conjNormal g).action huσ (fun h => huτ (MulAut.conjNormal g h)) hσ
    (τ.isIrreducible_conjNormal g hτ) ⟨T,hT⟩ hg
  exact ⟨g,e.toContinuousLinearEquiv,he⟩

variable {ι : Type i} {κ : Type k} [Fintype ι] [Fintype κ]
  {δ : ι → HilbertRepresentation.{v,w} H} {ρ : κ → HilbertRepresentation.{v,l} G}

omit [IsTopologicalGroup G] [H.Normal] in
private theorem exists_nonzero_projection_of_embedding (hu : π.IsUnitary)
    (hs : π.IsOrthogonalSumOf ρ) (j : σ.Space →ₗᵢ[ℂ] π.Space)
    (hj : ∀ (h : H) x, j (σ.action h x) = π.action h (j x)) (hn : Nontrivial σ.Space) :
    ∃ a, ∃ A : σ.Space →L[ℂ] (ρ a).Space, A ≠ 0 ∧
      ∀ (h : H) x, A (σ.action h x) = (ρ a).action h (A x) := by
  obtain ⟨b,hb,_,hsum⟩ := hs
  obtain ⟨x,hx⟩ := exists_ne (0 : σ.Space)
  obtain ⟨y,hy⟩ := hsum (j x)
  change ∑ a, b a (y a) = j x at hy
  obtain ⟨a,ha⟩ : ∃ a, (b a).toContinuousLinearMap.adjoint (j x) ≠ 0 := by
    by_contra! hz
    apply hx
    apply j.injective
    rw [map_zero,← inner_self_eq_zero (𝕜 := ℂ)]
    conv_lhs => lhs; rw [← hy]
    rw [sum_inner]
    refine Finset.sum_eq_zero fun a _ => ?_
    change ⟪(b a).toContinuousLinearMap (y a), j x⟫_ℂ = 0
    rw [← ContinuousLinearMap.adjoint_inner_right, hz, inner_zero_right]
  let p := (b a).toContinuousLinearMap.adjoint
  have hp : ∀ g x, p (π.action g x) = (ρ a).action g (p x) :=
    adjoint_mem_boundedIntertwiners (ρ a).action π.action
      (isUnitary_of_isometricEmbedding (b a) (hb a).2 hu) hu ⟨(b a).toContinuousLinearMap,(hb a).2⟩
  refine ⟨a,p.comp j.toContinuousLinearMap,fun h => ha (DFunLike.congr_fun h x),fun h y => ?_⟩
  change p (j (σ.action h y)) = _
  rw [hj,hp]
  rfl

theorem IsOrthogonalSumOf.card_le_of_pairwiseNonconjugate (hs : π.IsOrthogonalSumOf ρ)
    (hu : π.IsUnitary) (hr : (π.restrict H).IsOrthogonalSumOf δ)
    {β : Type*} [Fintype β] (s : β → ι) (hsep : PairwiseNonconjugate (fun a => δ (s a))) :
    Fintype.card β ≤ Fintype.card κ := by
  obtain ⟨j,hj,_,_⟩ := hr
  obtain ⟨b,hb,_,_⟩ := id hs
  have hu' (a : ι) := isUnitary_of_isometricEmbedding (j a) (hj a).2
    (show (π.restrict H).IsUnitary from fun h => hu h)
  choose p hp using fun a : β => exists_nonzero_projection_of_embedding (σ := δ (s a)) hu hs
    (j (s a)) (hj (s a)).2 (hj (s a)).1.1
  refine Fintype.card_le_of_injective p fun a c he => ?_
  by_contra hne
  obtain ⟨A,ha,hA⟩ := hp a
  have hc := hp c
  rw [← he] at hc
  obtain ⟨B,hb',hB⟩ := hc
  obtain ⟨g,hg⟩ := exists_equivalent_conjNormal_of_common_occurrence (hb (p a)).1
    (isUnitary_of_isometricEmbedding (b (p a)) (hb (p a)).2 hu) (hj (s a)).1 (hu' (s a))
    (hj (s c)).1 (hu' (s c)) A B ha hb' hA hB
  exact hsep a c hne g hg

end Langlands.RealReductive.HilbertRepresentation
