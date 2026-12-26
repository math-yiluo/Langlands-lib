import Langlands.Endoscopy.Weighted.DiagonalSimple

/-! # First-order nonvanishing on a diagonal chart -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.DiagonalChart
open MvPolynomial AffineFamily

set_option maxHeartbeats 800000

universe u v w
variable {K : Type u} [Field K] {σ : Type v} [Fintype σ] (D : DiagonalChart K σ) (n : ℕ)

/-- Polynomial differentiation in the cleared tangent direction. -/
def tangent (p : MvPolynomial (Option σ) K) := along (D.direction n) p

private theorem tangent_pow (a : Option σ) :
    D.tangent n (X a ^ n) = (n : MvPolynomial (Option σ) K) * X a ^ (n-1) * D.direction n a := by
  classical
  rw [tangent, along, Finset.sum_eq_single a]
  · rw [pderiv_pow, pderiv_X_self, mul_one]
  · intro j _ hj
    rw [pderiv_pow, pderiv_X_of_ne (Ne.symm hj), mul_zero, zero_mul]
  · simp

theorem tangent_equation (i : σ) : D.tangent n (D.equation n i) = 0 := by
  have hc (x : K) : D.tangent n (C x) = 0 := by simp [tangent, along]
  have hs (p q : MvPolynomial (Option σ) K) :
      D.tangent n (p-q) = D.tangent n p - D.tangent n q := by
    simp only [tangent, along, map_sub, sub_mul, Finset.sum_sub_distrib]
  rw [equation, hs, tangent_pow, tangent, along_add, along_mul]
  unfold tangent at hc
  rw [hc, hc, zero_mul, zero_add, zero_add, ← tangent, tangent_pow,
    mul_assoc, direction_relation]
  ring

theorem tangent_mem_relations {p : MvPolynomial (Option σ) K} (hp : p ∈ D.relations n) :
    D.tangent n p ∈ D.relations n := by
  unfold relations Ideal.span at hp
  induction hp using Submodule.span_induction with
  | mem x h =>
    obtain ⟨i, rfl⟩ := h
    rw [tangent_equation]
    exact Ideal.zero_mem _
  | zero => simp [tangent, along]
  | add p q _ _ hp hq =>
    rw [tangent, along_add]
    exact Ideal.add_mem _ hp hq
  | smul a p hp h =>
    rw [smul_eq_mul, tangent, along_mul]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hp) (Ideal.mul_mem_left _ _ h)

private theorem along_mem_sq {τ : Type*} [Fintype τ] (v : τ → MvPolynomial τ K)
    (I : Ideal (MvPolynomial τ K)) {p : MvPolynomial τ K} (hp : p ∈ I ^ 2) : along v p ∈ I := by
  rw [sq] at hp
  refine Submodule.mul_induction_on hp ?_ ?_
  · intro a ha b hb
    rw [along_mul]
    exact I.add_mem (I.mul_mem_left _ hb) (I.mul_mem_right _ ha)
  · intro a b ha hb
    rw [along_add]
    exact I.add_mem ha hb

/-- At a point off the marked fibre, a simple equation is outside the
square of the point ideal in the chart ring. -/
theorem notMem_sq_of_simple {p : MvPolynomial (Option σ) K} (hs : Simple.{u,v,w} D n p)
    {Ω : Type w} [Field Ω] [Algebra K Ω] (φ : D.Coord n →ₐ[K] Ω) (ht : φ (D.t n) ≠ 0) :
    Ideal.Quotient.mk (D.relations n) p ∉ (RingHom.ker φ) ^ 2 := by
  let q := Ideal.Quotient.mkₐ K (D.relations n)
  let ψ := φ.comp q
  let z := ψ ∘ X
  have he (a : MvPolynomial (Option σ) K) : aeval z a = φ (q a) := by
    change aeval (ψ ∘ X) a = ψ a
    rw [← aeval_unique ψ]
  have hr (a : MvPolynomial (Option σ) K) (ha : a ∈ D.relations n) : aeval z a = 0 := by
    rw [he, show q a = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
  let I := Ideal.comap q (RingHom.ker φ)
  intro hp
  have hm : Ideal.map q (I ^ 2) = (RingHom.ker φ) ^ 2 := by
    rw [Ideal.map_pow, Ideal.map_comap_of_surjective q Ideal.Quotient.mk_surjective]
  rw [← hm] at hp
  obtain ⟨a, ha, heq⟩ := (Ideal.mem_map_iff_of_surjective q Ideal.Quotient.mk_surjective).mp hp
  have hz : aeval z p = 0 := by
    rw [he, ← show q a = q p from heq]
    exact (Ideal.pow_le_self (by decide : 2 ≠ 0)) ha
  have hd := (hs Ω z (fun i => hr _ (Ideal.subset_span (Set.mem_range_self i))) ht hz).2
  have ha' : aeval z (D.tangent n a) = 0 := by
    rw [he]
    exact along_mem_sq (D.direction n) I ha
  have hap : p - a ∈ D.relations n := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_sub, sub_eq_zero]
    exact heq.symm
  have h := hr _ (D.tangent_mem_relations n hap)
  have hadd : D.tangent n (p-a) + D.tangent n a = D.tangent n p := by
    rw [tangent, tangent, ← along_add, sub_add_cancel]; rfl
  apply hd
  change aeval z (D.tangent n p) = 0
  rw [← hadd, map_add, h, ha', add_zero]

end Langlands.Endoscopy.Weighted.DiagonalChart
