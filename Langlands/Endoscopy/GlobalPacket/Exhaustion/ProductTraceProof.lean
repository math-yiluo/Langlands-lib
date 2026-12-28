import Langlands.Endoscopy.GlobalPacket.Exhaustion.ProductTrace
import Langlands.Analysis.TraceClassIdealProof

/-! # Finite rank expansions of restricted products -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
open Langlands.Analysis.OperatorIdeals InnerProductSpace
open scoped InnerProductSpace Classical

namespace Langlands.Endoscopy.GlobalPacket.Exhaustion
universe w

section FiniteRank
variable {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

private theorem one_trace (u v : V) :
    IsTraceClass (rankOne ℂ u v) ∧ operatorTrace (rankOne ℂ u v) = ⟪v, u⟫_ℂ := by
  let i := ContinuousLinearMap.toSpanSingleton ℂ u
  let p := innerSL ℂ v
  obtain ⟨ht, he⟩ := operatorTrace_finite_compression i p
  refine ⟨ht, he.trans ?_⟩
  rw [operatorTrace_eq_sum_diagonal (OrthonormalBasis.singleton Unit ℂ)]
  simp [i, p]

private theorem finite_trace {J : Type} (s : Finset J) (u v : J → V) :
    IsTraceClass (∑ j ∈ s, rankOne ℂ (u j) (v j)) ∧
    operatorTrace (∑ j ∈ s, rankOne ℂ (u j) (v j)) = ∑ j ∈ s, ⟪v j, u j⟫_ℂ := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact ⟨isTraceClass_zero, operatorTrace_zero⟩
  | @insert j s hj h =>
    obtain ⟨hc, he⟩ := one_trace (u j) (v j)
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    refine ⟨isTraceClass_add _ _ hc h.1, ?_⟩
    rw [operatorTrace_add _ _ hc h.1, he, h.2]

/-- Expand all operators taking values in the same finite-dimensional space
with a common family of output vectors. -/
theorem range_expansion (M : Submodule ℂ V) [FiniteDimensional ℂ M] :
    ∃ (n : ℕ) (u : Fin n → V), ∀ B : V →L[ℂ] V, (∀ y, B y ∈ M) →
    ∃ v : Fin n → V,
      (∀ x y, ⟪x, B y⟫_ℂ = ∑ j, ⟪x, u j⟫_ℂ * ⟪v j, y⟫_ℂ) ∧
      operatorTrace B = ∑ j, ⟪v j, u j⟫_ℂ := by
  let b := stdOrthonormalBasis ℂ M
  let u := fun j => (b j).val
  refine ⟨_, u, fun B hB => ?_⟩
  let v := fun j => B.adjoint (u j)
  have e : B = ∑ j, rankOne ℂ (u j) (v j) := by
    apply ContinuousLinearMap.ext
    intro y
    let z : M := ⟨B y, hB y⟩
    have hz := congrArg M.subtype (b.sum_repr' z)
    rw [map_sum] at hz
    simp only [sum_apply, rankOne_apply, v,
      ContinuousLinearMap.adjoint_inner_left]
    exact hz.symm
  refine ⟨v, ?_, e.symm ▸ (finite_trace Finset.univ u v).2⟩
  intro x y
  conv_lhs => rw [e]
  simp only [sum_apply, rankOne_apply, inner_sum, inner_smul_right]
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

private theorem finite_expansion (B : V →L[ℂ] V)
    (hf : FiniteDimensional ℂ (LinearMap.range B.toLinearMap)) :
    ∃ (n : ℕ) (u v : Fin n → V),
      (∀ x y, ⟪x, B y⟫_ℂ = ∑ j, ⟪x, u j⟫_ℂ * ⟪v j, y⟫_ℂ) ∧
      operatorTrace B = ∑ j, ⟪v j, u j⟫_ℂ := by
  obtain ⟨n, u, h⟩ := range_expansion (LinearMap.range B.toLinearMap)
  exact ⟨n, u, h B (fun y => ⟨y, rfl⟩)⟩

end FiniteRank

namespace UnitaryFactors.Product
variable {A I : Type} [Group A] [TopologicalSpace A] {P : UnitaryFactors.{w} A I}
    (R : P.Product)

private theorem elem_ext {B C : R.V →L[ℂ] R.V}
    (he : ∀ x y, ⟪R.vec x, B (R.vec y)⟫_ℂ = ⟪R.vec x, C (R.vec y)⟫_ℂ) : B = C := by
  suffices h : ∀ y ∈ Submodule.span ℂ (Set.range R.vec), B y = C y from
    ContinuousLinearMap.ext fun y => closure_minimal
      (s := (Submodule.span ℂ (Set.range R.vec) : Set R.V)) (t := {x | B x = C x})
      (fun x hx => h x hx) (isClosed_eq B.continuous C.continuous) (R.dense y)
  intro y hy
  induction hy using Submodule.span_induction with
  | mem y h =>
    obtain ⟨a, rfl⟩ := h
    refine R.dense.eq_of_inner_right ℂ ?_
    intro x hx
    change x ∈ Submodule.span ℂ (Set.range R.vec) at hx
    induction hx using Submodule.span_induction with
    | mem x h => obtain ⟨b, rfl⟩ := h; exact he b a
    | zero => simp
    | add _ _ _ _ h k => rw [inner_add_left, inner_add_left, h, k]
    | smul c _ _ h => rw [inner_smul_left, inner_smul_left, h]
  | zero => simp
  | add _ _ _ _ h k => rw [map_add, map_add, h, k]
  | smul c _ _ h => rw [map_smul, map_smul, h]

private theorem pair_eq_prod (x y : P.Family) (S : Finset I)
    (hx : ∀ i ∉ S, x.val i = P.unit i) (hy : ∀ i ∉ S, y.val i = P.unit i) :
    ⟪R.vec x, R.vec y⟫_ℂ = ∏ i ∈ S, ⟪x.val i, y.val i⟫_ℂ := by
  rw [R.pairing]
  apply finprod_eq_prod_of_mulSupport_subset
  intro i hi
  by_contra h
  apply hi
  change ⟪x.val i, y.val i⟫_ℂ = 1
  rw [hx i h, hy i h]
  exact inner_self_eq_one_of_norm_eq_one (P.normalized i)


private theorem expand_prod {T S : Finset I} (h : T ⊆ S) {n : T → ℕ}
    (f : I → ℂ) (g : ((i : T) → Fin (n i)) → I → ℂ)
    (b : (i : T) → Fin (n i) → ℂ)
    (hf : ∀ i : T, f i = ∑ j, b i j)
    (hg : ∀ d (i : T), g d i = b i (d i))
    (hout : ∀ d i, i ∈ S → i ∉ T → g d i = f i) :
    ∏ i ∈ S, f i = ∑ d, ∏ i ∈ S, g d i := by
  have e : ∏ i ∈ T, f i = ∏ i : T, ∑ j, b i j := by
    rw [← T.prod_attach f]
    exact Finset.prod_congr rfl (fun i _ => hf i)
  rw [← Finset.prod_sdiff h, e, Fintype.prod_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [← Finset.prod_sdiff h (f := g d), ← T.prod_attach (g d)]
  exact congrArg₂ (· * ·)
    (Finset.prod_congr rfl fun i hi => (hout d i (Finset.mem_sdiff.mp hi).1 (Finset.mem_sdiff.mp hi).2).symm)
    (Finset.prod_congr rfl fun i _ => (hg d i).symm)

/-- Form one elementary family from a simultaneous choice of local indices. -/
def assemble {T : Finset I} {n : T → ℕ} (u : (i : T) → Fin (n i) → P.H i)
    (d : (i : T) → Fin (n i)) : P.Family :=
  ⟨fun i => if hi : i ∈ T then u ⟨i, hi⟩ (d ⟨i, hi⟩) else P.unit i,
    T, fun _ hi => dite_eq_right hi⟩

private theorem assemble_in {T : Finset I} {n : T → ℕ} (u : (i : T) → Fin (n i) → P.H i)
    (d : (i : T) → Fin (n i)) (i : T) : (assemble u d).val i = u i (d i) := by
  simp only [assemble, dite_eq_left i.property]

private theorem assemble_out {T : Finset I} {n : T → ℕ} (u : (i : T) → Fin (n i) → P.H i)
    (d : (i : T) → Fin (n i)) (i : I) (hi : i ∉ T) : (assemble u d).val i = P.unit i :=
  dite_eq_right hi

/-- A simultaneous choice of one term at each displayed place gives one
rank one term on the restricted product. -/
theorem eq_sum_rankOne {B : R.V →L[ℂ] R.V} {L : ∀ i, P.H i →L[ℂ] P.H i}
    (h : R.Factors B L) {T : Finset I} {n : T → ℕ}
    (u v : (i : T) → Fin (n i) → P.H i)
    (he : ∀ (i : T) x y, ⟪x, L i y⟫_ℂ = ∑ j, ⟪x, u i j⟫_ℂ * ⟪v i j, y⟫_ℂ)
    (hp : ∀ i ∉ T, ∀ x, L i x = ⟪P.unit i, x⟫_ℂ • P.unit i) :
    B = ∑ d, rankOne ℂ (R.vec (assemble u d)) (R.vec (assemble v d)) := by
  let U := assemble u
  let W := assemble v
  change B = ∑ d, rankOne ℂ (R.vec (U d)) (R.vec (W d))
  apply R.elem_ext
  intro x y
  obtain ⟨S, hS, hx, hy, hxy⟩ := h x y T
  rw [hxy]
  simp only [sum_apply, rankOne_apply, inner_sum, inner_smul_right]
  refine Eq.trans (expand_prod hS _
    (fun d i => ⟪x.val i, (U d).val i⟫_ℂ * ⟪(W d).val i, y.val i⟫_ℂ)
    (fun i j => ⟪x.val i, u i j⟫_ℂ * ⟪v i j, y.val i⟫_ℂ)
    (fun i => he i _ _) ?_ ?_) ?_
  · intro d i
    simp only [U, W, assemble_in]
  · intro d i _ hi
    rw [hp i hi, inner_smul_right, mul_comm]
    simp only [U, W, assemble_out _ _ i hi]
  · refine Finset.sum_congr rfl fun d _ => ?_
    rw [R.pair_eq_prod x (U d) S hx (fun i hi => assemble_out _ _ i (mt (@hS i) hi)),
        R.pair_eq_prod (W d) y S (fun i hi => assemble_out _ _ i (mt (@hS i) hi)) hy,
        mul_comm, Finset.prod_mul_distrib]

end UnitaryFactors.Product

open UnitaryFactors.Product in
theorem productTrace : ProductTraceStatement.{w} := by
  intro A I _ _ P R B L h
  constructor
  · rintro ⟨i, hi⟩
    apply R.elem_ext
    intro x y
    obtain ⟨S, hS, _, _, he⟩ := h x y {i}
    rw [he, zero_apply, inner_zero_right]
    apply Finset.prod_eq_zero (hS (Finset.mem_singleton_self i))
    rw [hi, zero_apply, inner_zero_right]
  intro T hf hp
  choose n u v he ht using fun i : T => finite_expansion (L i.val) (hf _ i.property)
  let U := assemble u
  let W := assemble v
  have eq := R.eq_sum_rankOne h u v he hp
  rw [eq]
  obtain ⟨hc, ht'⟩ := finite_trace Finset.univ (fun d => R.vec (U d)) (fun d => R.vec (W d))
  refine ⟨hc, ht'.trans (Eq.symm ?_)⟩
  refine Eq.trans (expand_prod (Finset.Subset.refl T) _
    (fun d i => ⟪(W d).val i, (U d).val i⟫_ℂ)
    (fun i j => ⟪v i j, u i j⟫_ℂ) ht ?_ ?_) ?_
  · intro d i
    simp only [U, W, assemble_in]
  · exact fun _ _ hi hn => (hn hi).elim
  · exact Finset.sum_congr rfl fun d _ =>
      (R.pair_eq_prod _ _ T (assemble_out v d) (assemble_out u d)).symm

end Langlands.Endoscopy.GlobalPacket.Exhaustion
