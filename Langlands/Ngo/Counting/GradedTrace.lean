import Langlands.Ngo.Counting.GradedPowers
import Langlands.Cohomology.Weights.PowerTraces

/-! # Alternating traces and characteristic polynomials of graded automorphisms -/

noncomputable section
set_option autoImplicit false
open Polynomial Langlands.Cohomology.Weights
open scoped Classical

namespace Langlands.Ngo.Counting

variable {K : Type*} [Field K]
  {V : ℤ → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
  [∀ i, FiniteDimensional K (V i)] (F : ∀ i, V i ≃ₗ[K] V i)

/-- Graded characteristic polynomials in the original coefficient field. -/
def gradedCharpoly (i : ℤ) : K[X] := (F i).toLinearMap.charpoly

/-- The alternating trace of one power of the graded automorphism. -/
def gradedPowerTrace (n : ℕ) : K :=
  ∑ᶠ i : ℤ, (i.negOnePow : ℤ) • LinearMap.trace K _ ((F i).toLinearMap ^ n)

theorem gradedCharpoly_monic (i : ℤ) : (gradedCharpoly F i).Monic :=
  LinearMap.charpoly_monic _

theorem gradedCharpoly_eval_zero (j : K →+* ℂ) (i : ℤ) :
    ((gradedCharpoly F i).map j).eval 0 ≠ 0 := by
  rw [eval_zero_map, map_ne_zero_iff _ j.injective]
  exact charpoly_eval_zero_ne_zero_of_isUnit _ ((Module.End.isUnit_iff _).mpr (F i).bijective)

theorem gradedPowerTrace_map (j : K →+* ℂ) (s : Finset ℤ)
    (hs : ∀ i ∉ s, Subsingleton (V i)) (n : ℕ) :
    j (gradedPowerTrace F n) = ∑ i ∈ s, (i.negOnePow : ℤ) •
      rootPowerSum ((gradedCharpoly F i).map j) n := by
  have h : Function.support (fun i : ℤ => (i.negOnePow : ℤ) •
      LinearMap.trace K _ ((F i).toLinearMap ^ n)) ⊆ (s : Set ℤ) := by
    intro i hi
    by_contra hn
    have := hs i hn
    apply hi
    simp only [Subsingleton.elim ((F i).toLinearMap ^ n) 0, map_zero, smul_zero]
  rw [gradedPowerTrace, finsum_eq_sum_of_support_subset _ h, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul]
  exact congrArg ((i.negOnePow : ℤ) • ·) (complexPowerTrace_eq_rootPowerSum j
    (F i).toLinearMap ((Module.End.isUnit_iff _).mpr (F i).bijective) n)

variable {W : ℤ → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module K (W i)]
  [∀ i, FiniteDimensional K (W i)] (G : ∀ i, W i ≃ₗ[K] W i)

/-- Equality of alternating traces on a tail suffices for equality in each degree
when the roots have the prescribed complex weights after one embedding. -/
theorem gradedCharpoly_eq_of_weights (j : K →+* ℂ) {q : ℕ} (hq : 1 < q) {w : ℤ}
    (hV : ∃ s : Finset ℤ, ∀ i ∉ s, Subsingleton (V i))
    (hW : ∃ s : Finset ℤ, ∀ i ∉ s, Subsingleton (W i))
    (hF : ∀ i z, z ∈ ((gradedCharpoly F i).map j).roots → HasComplexWeight q (i + w) z)
    (hG : ∀ i z, z ∈ ((gradedCharpoly G i).map j).roots → HasComplexWeight q (i + w) z)
    {N : ℕ} (h : ∀ n ≥ N, gradedPowerTrace F n = gradedPowerTrace G n) :
    gradedCharpoly F = gradedCharpoly G := by
  obtain ⟨s, hs⟩ := hV
  obtain ⟨t, ht⟩ := hW
  funext i
  let u := insert i (s ∪ t)
  have hs' : ∀ a ∉ u, Subsingleton (V a) := fun a ha => hs a fun hmem =>
    ha (Finset.mem_insert_of_mem (Finset.mem_union_left _ hmem))
  have ht' : ∀ a ∉ u, Subsingleton (W a) := fun a ha => ht a fun hmem =>
    ha (Finset.mem_insert_of_mem (Finset.mem_union_right _ hmem))
  apply Polynomial.map_injective j j.injective
  refine (separatedRoots_of_weights hq (P := fun a => (gradedCharpoly F a).map j)
    (Q := fun a => (gradedCharpoly G a).map j) hF hG).eq_of_eventual u
    (fun a => (gradedCharpoly_monic F a).map j) (fun a => (gradedCharpoly_monic G a).map j)
    (gradedCharpoly_eval_zero F j) (gradedCharpoly_eval_zero G j) (N := N) ?_ i
    (Finset.mem_insert_self _ _)
  intro n hn
  exact (gradedPowerTrace_map F j u hs' n).symm.trans
    ((congrArg j (h n hn)).trans (gradedPowerTrace_map G j u ht' n))

/-- In the other direction there is no weight requirement. -/
theorem trace_pow_eq_of_gradedCharpoly_eq (j : K →+* ℂ) (h : gradedCharpoly F = gradedCharpoly G)
    (i : ℤ) (n : ℕ) : LinearMap.trace K _ ((F i).toLinearMap ^ n) =
      LinearMap.trace K _ ((G i).toLinearMap ^ n) := by
  apply j.injective
  exact (complexPowerTrace_eq_rootPowerSum j (F i).toLinearMap
    ((Module.End.isUnit_iff _).mpr (F i).bijective) n).trans
    ((congrArg (fun p : K[X] => rootPowerSum (p.map j) n) (congrFun h i)).trans
      (complexPowerTrace_eq_rootPowerSum j (G i).toLinearMap
        ((Module.End.isUnit_iff _).mpr (G i).bijective) n).symm)

end Langlands.Ngo.Counting
