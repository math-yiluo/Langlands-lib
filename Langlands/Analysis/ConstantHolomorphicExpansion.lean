import Langlands.Analysis.ConstantHolomorphicSystem

/-! # Finite exponential-polynomial expansions of constant systems -/

noncomputable section

open Set
open scoped BigOperators

set_option autoImplicit false

namespace Langlands.Analysis

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- In coordinate space, the exponential with weight `μ` multiplied by the monomial of degree `d`. -/
def coordinateExponentialMonomial (μ : ι → ℂ) (d : ι → ℕ) (x : ι → ℂ) : ℂ :=
  Complex.exp (∑ i, μ i * x i) * ∏ i, x i ^ d i

/-- A solution of a constant system on all of complex coordinate space is a finite sum of
exponential monomials with fixed vector coefficients. -/
theorem exists_expPolynomial_of_mem_constantHolomorphicSystemSolutions
    [FiniteDimensional ℂ E] {A : ι → E →L[ℂ] E} {F : (ι → ℂ) → E}
    (hF : F ∈ holomorphicSystemSolutions (fun i _ => A i) univ) :
    ∃ (m : ℕ) (μ : Fin m → ι → ℂ) (d : Fin m → ι → ℕ) (v : Fin m → E),
      ∀ x, F x = ∑ l, coordinateExponentialMonomial (μ l) (d l) x • v l := by
  classical
  have expand (s : Finset ι) :
      ∃ (m : ℕ) (μ : Fin m → ι → ℂ) (d : Fin m → ι → ℕ) (v : Fin m → E),
        ∀ x : ι → ℂ, F (∑ i ∈ s, Pi.single i (x i)) =
          ∑ l, (∏ i ∈ s, (Complex.exp (μ l i * x i) * x i ^ d l i)) • v l := by
    induction s using Finset.induction_on with
    | empty =>
        exact ⟨1, fun _ _ => 0, fun _ _ => 0, fun _ => F 0, by simp⟩
    | @insert i s hi ih =>
        obtain ⟨m, μ, d, v, hv⟩ := ih
        choose M D c hc using fun l => exists_expPolynomial_constantSystemEvolution (A i) (v l)
        let keys := (Finset.univ : Finset (Fin m)).sigma fun l =>
          (M l).sigma fun a => Finset.range (D l a)
        let equiv : keys ≃ Fin (Fintype.card keys) := Fintype.equivFin keys
        let μ' (k : Σ l : Fin m, Σ _ : ℂ, ℕ) := Function.update (μ k.1) i k.2.1
        let d' (k : Σ l : Fin m, Σ _ : ℂ, ℕ) := Function.update (d k.1) i k.2.2
        refine ⟨_, fun l => μ' (equiv.symm l), fun l => d' (equiv.symm l),
          fun l => c (equiv.symm l).1.1 (equiv.symm l).1.2.1 (equiv.symm l).1.2.2, fun x => ?_⟩
        let term (k : Σ l : Fin m, Σ _ : ℂ, ℕ) :=
          (∏ j ∈ insert i s, (Complex.exp (μ' k j * x j) * x j ^ d' k j)) • c k.1 k.2.1 k.2.2
        change F _ = ∑ l, term (equiv.symm l)
        rw [equiv.symm.sum_comp (fun k : keys => term k), Finset.sum_coe_sort,
          Finset.sum_insert hi, add_comm,
          eq_constantSystemEvolution_of_mem_holomorphicSystemSolutions hF, hv, map_sum]
        simp only [keys, term, Finset.sum_sigma, map_smul, hc, Finset.smul_sum, ← mul_smul]
        apply Finset.sum_congr rfl
        intro l _
        apply Finset.sum_congr rfl
        intro a _
        apply Finset.sum_congr rfl
        intro n _
        rw [Finset.prod_insert hi]
        have hprod :
            (∏ j ∈ s, (Complex.exp (μ' ⟨l, a, n⟩ j * x j) * x j ^ d' ⟨l, a, n⟩ j)) =
              ∏ j ∈ s, (Complex.exp (μ l j * x j) * x j ^ d l j) := by
          apply Finset.prod_congr rfl
          intro j hj
          have hji : j ≠ i := fun h => hi (h ▸ hj)
          simp [μ', d', Function.update_of_ne hji]
        rw [hprod]
        simp only [μ', d', Function.update_self]
        rw [mul_comm]
  obtain ⟨m, μ, d, v, hv⟩ := expand Finset.univ
  refine ⟨m, μ, d, v, fun x => ?_⟩
  have hx : (∑ i, Pi.single i (x i)) = x := by
    ext j
    rw [Finset.sum_apply]
    exact Fintype.sum_pi_single j x
  simpa only [hx, coordinateExponentialMonomial, Complex.exp_sum, Finset.prod_mul_distrib]
    using hv x

end Langlands.Analysis
