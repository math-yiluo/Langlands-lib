import Langlands.Analysis.LogarithmicSeriesUniqueness
import Langlands.Analysis.MvPolynomialEvaluationSum
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! # Regrouping bounded-degree logarithmic series -/

noncomputable section

open Set MvPolynomial
open scoped Classical

set_option autoImplicit false

namespace Langlands.Analysis

variable {ι J : Type*} [Fintype ι]

/-- A polynomial evaluated at real logarithmic coordinates, multiplied by its
exponential weight. -/
def logarithmicPolynomialTerm (p : MvPolynomial ι ℂ) (η : ι → ℂ) (x : ι → ℝ) : ℂ :=
  eval (fun i => (x i : ℂ)) p * Complex.exp (logarithmicExponentEvaluation η x)

omit [Fintype ι] in
theorem HasLogarithmicExponentShiftCover.mono {K L : Set (ι → ℂ)}
    (hL : HasLogarithmicExponentShiftCover L) (hKL : K ⊆ L) :
    HasLogarithmicExponentShiftCover K := by
  obtain ⟨B, hB⟩ := hL
  exact ⟨B, fun η hη => hB η (hKL hη)⟩

omit [Fintype ι] in
theorem HasLogarithmicExponentShiftCover.union {K L : Set (ι → ℂ)}
    (hK : HasLogarithmicExponentShiftCover K) (hL : HasLogarithmicExponentShiftCover L) :
    HasLogarithmicExponentShiftCover (K ∪ L) := by
  obtain ⟨B, hB⟩ := hK
  obtain ⟨C, hC⟩ := hL
  refine ⟨B ∪ C, fun η hη => ?_⟩
  rcases hη with hη | hη
  · obtain ⟨μ, hμ, n, he⟩ := hB η hη
    exact ⟨μ, Finset.mem_union_left _ hμ, n, he⟩
  · obtain ⟨μ, hμ, n, he⟩ := hC η hη
    exact ⟨μ, Finset.mem_union_right _ hμ, n, he⟩

/-- On a nonempty open set of real logarithmic coordinates, absolute convergence and
a uniform degree bound allow all the coefficients at a fixed exponent to be summed.
The fiber identity then holds at every real point. -/
theorem exists_regroupedLogarithmicPolynomial
    (freq : J → ι → ℂ) (p : J → MvPolynomial ι ℂ) (D : ℕ)
    {U : Set (ι → ℝ)} (hU : IsOpen U) (hne : U.Nonempty)
    (hdegree : ∀ j, (p j).totalDegree ≤ D)
    (habs : ∀ x ∈ U, Summable (fun j => ‖logarithmicPolynomialTerm (p j) (freq j) x‖))
    (η : ι → ℂ) :
    ∃ q : MvPolynomial ι ℂ, q.totalDegree ≤ D ∧
      ∀ x : ι → ℝ,
        HasSum (fun j : {j // freq j = η} => logarithmicPolynomialTerm (p j.val) (freq j.val) x)
          (logarithmicPolynomialTerm q η x) := by
  let e (x : ι → ℝ) := Complex.exp (logarithmicExponentEvaluation η x)
  have hterm (x : ι → ℝ) (j : {j // freq j = η}) :
      logarithmicPolynomialTerm (p j.val) (freq j.val) x =
        eval (fun i => (x i : ℂ)) (p j.val) * e x := by
    rw [j.property]
    rfl
  obtain ⟨q, hq, hsum⟩ := exists_hasSum_eval_of_bounded_totalDegree
    (fun j : {j // freq j = η} => p j.val) D hU hne (fun j => hdegree j.val) (by
      intro x hx
      have h := ((habs x hx).subtype (freq ⁻¹' {η})).mul_right ‖(e x)⁻¹‖
      change Summable (fun j : {j // freq j = η} =>
        ‖logarithmicPolynomialTerm (p j.val) (freq j.val) x‖ * ‖(e x)⁻¹‖) at h
      have hnorm : ‖e x‖ * ‖(e x)⁻¹‖ = 1 := by
        rw [← norm_mul, mul_inv_cancel₀ (Complex.exp_ne_zero _), norm_one]
      simpa only [hterm, norm_mul, mul_assoc, hnorm, mul_one] using h)
  exact ⟨q, hq, fun x => by
    simp only [hterm]
    exact (hsum x).2.mul_right (e x)⟩

/-- Two absolutely convergent logarithmic polynomial series with bounded degree and
integer-shift covers have identical coefficients if their sums agree on a product
of real half-lines. -/
theorem eq_of_hasSum_logarithmicPolynomial_eq
    (p q : (ι → ℂ) → MvPolynomial ι ℂ) (D N : ℕ) (r : ι → ℝ)
    (hp : HasLogarithmicExponentShiftCover {η | p η ≠ 0})
    (hq : HasLogarithmicExponentShiftCover {η | q η ≠ 0})
    (hDp : ∀ η, (p η).totalDegree ≤ D) (hNq : ∀ η, (q η).totalDegree ≤ N)
    {F : (ι → ℝ) → ℂ}
    (hP : ∀ x, (∀ i, x i < r i) →
      (Summable fun η => ‖logarithmicPolynomialTerm (p η) η x‖) ∧
      HasSum (fun η => logarithmicPolynomialTerm (p η) η x) (F x))
    (hQ : ∀ x, (∀ i, x i < r i) →
      (Summable fun η => ‖logarithmicPolynomialTerm (q η) η x‖) ∧
      HasSum (fun η => logarithmicPolynomialTerm (q η) η x) (F x)) :
    p = q := by
  let t (η : ι → ℂ) := p η - q η
  have hcover : HasLogarithmicExponentShiftCover {η | t η ≠ 0} :=
    (hp.union hq).mono (by
      intro η hη
      by_contra hn
      have h := not_or.mp (show ¬ (p η ≠ 0 ∨ q η ≠ 0) from hn)
      exact hη (by simp [t, not_not.mp h.1, not_not.mp h.2]))
  have hdegree (η : ι → ℂ) : (t η).totalDegree ≤ max D N :=
    (totalDegree_sub _ _).trans (max_le_max (hDp η) (hNq η))
  have hsub (x : ι → ℝ) (η : ι → ℂ) : logarithmicPolynomialTerm (t η) η x =
      logarithmicPolynomialTerm (p η) η x - logarithmicPolynomialTerm (q η) η x := by
    simp only [logarithmicPolynomialTerm, t, map_sub, sub_mul]
  have hz := eval_eq_zero_of_hasSum_logarithmicPolynomial_zero t (max D N) r hcover hdegree
    (fun x hx => by
      change (Summable fun η => ‖logarithmicPolynomialTerm (t η) η x‖) ∧
        HasSum (fun η => logarithmicPolynomialTerm (t η) η x) 0
      simp only [hsub]
      refine ⟨?_, by simpa only [sub_self] using (hP x hx).2.sub (hQ x hx).2⟩
      exact ((hP x hx).1.add (hQ x hx).1).of_nonneg_of_le (fun _ => norm_nonneg _)
        (fun _ => norm_sub_le _ _))
  funext η
  apply mvPolynomial_eq_of_eval_eq_on_open isOpen_univ (Set.univ_nonempty (α := ι → ℝ))
  intro x _
  exact sub_eq_zero.mp (by simpa only [t, map_sub] using hz η x)

end Langlands.Analysis
