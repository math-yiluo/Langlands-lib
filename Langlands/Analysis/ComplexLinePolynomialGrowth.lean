import Langlands.Analysis.ComplexPolynomialNonvanishing
import Langlands.Analysis.CoordinatePolynomialInterpolation
import Langlands.Analysis.PuncturedPolynomialGrowth
import Mathlib.Topology.Algebra.MvPolynomial

/-! # Polynomial functions on a complex polynomial nonvanishing locus -/

noncomputable section

open Function Set
open scoped Topology

namespace Langlands.Analysis

private theorem complexAffineLine_update {ι : Type*} [DecidableEq ι]
    (x : ι → ℂ) (i : ι) (z : ℂ) :
    complexAffineLine (update x i 0) (update x i 1) z = update x i z := by
  ext j
  by_cases h : j = i
  · subst j
    simp [complexAffineLine]
  · simp [complexAffineLine, update_of_ne h]

/-- Polynomial restrictions of a uniformly bounded degree on complex lines
give a multivariate polynomial on a nonempty open parameter set. -/
theorem exists_mvPolynomial_of_line_polynomials {n : ℕ}
    (f : (Fin n → ℂ) → ℂ) (U : Set (Fin n → ℂ)) (ho : IsOpen U)
    (hU₀ : U.Nonempty) (d : ℕ)
    (hf : ∀ a b, (∃ z, complexAffineLine a b z ∈ U) →
      ∃ q : Polynomial ℂ, q.natDegree ≤ d ∧
        ∀ z, complexAffineLine a b z ∈ U → q.eval z = f (complexAffineLine a b z)) :
    ∃ Q : MvPolynomial (Fin n) ℂ, EqOn (fun x => Q.eval x) f U := by
  obtain ⟨a, ha⟩ := hU₀
  obtain ⟨V, hV, hVU⟩ := isOpen_pi_iff'.mp ho a ha
  let W := (univ : Set (Fin n)).pi V
  have haW : a ∈ W := fun i _ => (hV i).2
  have hWo : IsOpen W := isOpen_set_pi finite_univ fun i _ => (hV i).1
  have hVi (i : Fin n) : (V i).Infinite :=
    infinite_of_mem_nhds (a i) ((hV i).1.mem_nhds (hV i).2)
  have hs (x : Fin n → ℂ) (hx : ∀ i, x i ∈ V i) (i : Fin n) :
      ∃ q : Polynomial ℂ, q.natDegree ≤ d ∧ ∀ z ∈ V i, q.eval z = f (update x i z) := by
    have hline (z : ℂ) := complexAffineLine_update x i z
    obtain ⟨q, hq, he⟩ := hf (update x i 0) (update x i 1)
      ⟨x i, by rw [hline, update_eq_self]; exact hVU (fun j _ => hx j)⟩
    refine ⟨q, hq, fun z hz => ?_⟩
    rw [← hline z]
    exact he z (by
      rw [hline]
      apply hVU
      intro j _
      by_cases hj : j = i
      · subst j
        simpa only [update_self] using hz
      · simpa only [update_of_ne hj] using hx j)
  obtain ⟨Q, hQ⟩ := exists_mvPolynomial_of_coordinate_polynomials d f V hVi hs
  refine ⟨Q, fun x hx => ?_⟩
  obtain ⟨q, _, hq⟩ := hf a x ⟨0, by simpa only [complexAffineLine_zero] using ha⟩
  let T := (complexAffineLine a x) ⁻¹' W
  have hT : T.Infinite := infinite_of_mem_nhds 0 <|
    (hWo.preimage (continuous_complexAffineLine a x)).mem_nhds
      (by change complexAffineLine a x 0 ∈ W; simpa only [complexAffineLine_zero] using haW)
  have he : polynomialAlongLine Q a x = q := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply hT.mono
    intro z hz
    show (polynomialAlongLine Q a x).eval z = q.eval z
    rw [eval_polynomialAlongLine, hq z (hVU hz)]
    exact hQ _ (fun i => hz i (mem_univ i))
  simpa only [eval_polynomialAlongLine, complexAffineLine_one] using
    (congrArg (fun r : Polynomial ℂ => r.eval 1) he).trans
      (hq 1 (by simpa only [complexAffineLine_one] using hx))

/-- Holomorphic restrictions with bounded polynomial growth along every complex
line meeting a polynomial nonvanishing locus extend as a multivariate polynomial. -/
theorem exists_mvPolynomial_of_line_holomorphy_and_growth {n : ℕ}
    (p : MvPolynomial (Fin n) ℂ) (f : (Fin n → ℂ) → ℂ)
    (hU : ∃ x : Fin n → ℂ, p.eval x ≠ 0) (d : ℕ)
    (hf : ∀ a b, (∃ z, p.eval (complexAffineLine a b z) ≠ 0) →
      DifferentiableOn ℂ (f ∘ complexAffineLine a b)
        {z | p.eval (complexAffineLine a b z) ≠ 0} ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ z, p.eval (complexAffineLine a b z) ≠ 0 →
        ‖f (complexAffineLine a b z)‖ ≤ C * max 1 ‖z‖ ^ d) :
    ∃ Q : MvPolynomial (Fin n) ℂ, EqOn (fun x => Q.eval x) f {x | p.eval x ≠ 0} := by
  apply exists_mvPolynomial_of_line_polynomials f _
    (isOpen_ne_fun (MvPolynomial.continuous_eval p) continuous_const) hU d
  intro a b hab
  rcases id hab with ⟨z, hz⟩
  let r := polynomialAlongLine p a b
  have hr : r ≠ 0 := by
    intro he
    apply hz
    simpa only [r, eval_polynomialAlongLine, Polynomial.eval_zero] using
      congrArg (fun q : Polynomial ℂ => q.eval z) he
  let S := {z | r.IsRoot z}
  have hS : S.Finite := Polynomial.finite_setOfPred_isRoot hr
  have hmem (t : ℂ) : t ∈ Sᶜ ↔ p.eval (complexAffineLine a b t) ≠ 0 := by
    simp only [S, r, mem_compl_iff, mem_ofPred_eq, Polynomial.IsRoot.def, eval_polynomialAlongLine]
  have hSU : Sᶜ = {z | p.eval (complexAffineLine a b z) ≠ 0} := Set.ext hmem
  obtain ⟨hdiff, C, hC, hbound⟩ := hf a b hab
  obtain ⟨q, hq, he⟩ := exists_polynomial_of_finite_punctures_and_growth hS
    (hSU.symm ▸ hdiff) hC d (fun t ht => hbound t ((hmem t).mp ht))
  exact ⟨q, hq, fun t ht => he ((hmem t).mpr ht)⟩

end Langlands.Analysis
