import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# The multiplicity-one step of the two-place character identity

An abstract form of the argument of Deligne–Kazhdan–Vignéras §B.1.f ("formules d'orthogonalité
des caractères … jointes à l'inégalité de Schwartz"): a product `A(x) B(y)` of two functions
that is a sum `∑ q, χ_q(x') ∑ k, m_{q,k} ψ_{q,k}(y')` of products of linearly independent
functions, with positive integer multiplicities, has exactly one term with multiplicity one,
provided every expansion of `A` in the `χ_q`, and of `B` in each family `ψ_{q,·}`, has
coefficients of total squared absolute value `1`.
-/

namespace Langlands.JacquetLanglands

open scoped BigOperators

section MultiplicityOne

variable {X X' Y Y' Q : Type*} [Fintype Q] {K : Q → Type*} [∀ q, Fintype (K q)]

/-- The Schwarz step of DKV §B.1.f, abstract form. Let `R₁ ⊆ X × X'` and `R₂ ⊆ Y × Y'` be
relations (corresponding elements), `A : X → ℂ`, `B : Y → ℂ`, `χ q : X' → ℂ` and
`ψ q k : Y' → ℂ`, with multiplicities `m q k ≥ 1` and a member `(q₀, k₀)`. Assume:

* the `χ q` are linearly independent along `R₁`, and for each `q` the `ψ q k` are linearly
  independent along `R₂`;
* `A x B y = ∑ q, χ q x' ∑ k, m q k ψ q k y'` for all `R₁ x x'` and `R₂ y y'`;
* every expansion `A x = ∑ q, a q χ q x'` along `R₁` has `∑ q, ‖a q‖ ^ 2 = 1`, and every
  expansion `B y = ∑ k, b k ψ q k y'` along `R₂` has `∑ k, ‖b k‖ ^ 2 = 1`.

Then `∑ q, ∑ k, (m q k) ^ 2 = 1`. -/
theorem sum_sq_multiplicity_eq_one (R₁ : X → X' → Prop) (R₂ : Y → Y' → Prop)
    (A : X → ℂ) (B : Y → ℂ) (χ : Q → X' → ℂ) (ψ : (q : Q) → K q → Y' → ℂ)
    (m : (q : Q) → K q → ℕ) (hm : ∀ q k, 0 < m q k) (q₀ : Q) (k₀ : K q₀)
    (hind₁ : ∀ c : Q → ℂ, (∀ x x', R₁ x x' → ∑ q, c q * χ q x' = 0) → c = 0)
    (hind₂ : ∀ (q : Q) (c : K q → ℂ),
      (∀ y y', R₂ y y' → ∑ k, c k * ψ q k y' = 0) → c = 0)
    (hid : ∀ x x' y y', R₁ x x' → R₂ y y' →
      A x * B y = ∑ q, χ q x' * ∑ k, (m q k : ℂ) * ψ q k y')
    (hnorm₁ : ∀ a : Q → ℂ, (∀ x x', R₁ x x' → A x = ∑ q, a q * χ q x') →
      ∑ q, ‖a q‖ ^ 2 = 1)
    (hnorm₂ : ∀ (q : Q) (b : K q → ℂ), (∀ y y', R₂ y y' → B y = ∑ k, b k * ψ q k y') →
      ∑ k, ‖b k‖ ^ 2 = 1) :
    ∑ q, ∑ k, ((m q k : ℝ)) ^ 2 = 1 := by
  classical
  set S : Q → Y' → ℂ := fun q y' => ∑ k, (m q k : ℂ) * ψ q k y' with hS
  -- a point where the `q₀`-term at the second place does not vanish
  obtain ⟨y₀, y₀', hy₀, hS₀⟩ : ∃ y y', R₂ y y' ∧ S q₀ y' ≠ 0 := by
    by_contra! hcon
    have hz : (m q₀ k₀ : ℂ) = 0 :=
      congrFun (hind₂ q₀ (fun k => (m q₀ k : ℂ)) fun y y' h => hcon y y' h) k₀
    exact (hm q₀ k₀).ne' (by exact_mod_cast hz)
  -- a point where the whole sum does not vanish
  obtain ⟨x₀, x₀', hx₀, hT₀⟩ : ∃ x x', R₁ x x' ∧ ∑ q, χ q x' * S q y₀' ≠ 0 := by
    by_contra! hcon
    have hz := hind₁ (fun q => S q y₀') fun x x' h => by
      rw [← hcon x x' h]
      exact Finset.sum_congr rfl fun q _ => mul_comm _ _
    exact hS₀ (congrFun hz q₀)
  have hAB : A x₀ * B y₀ ≠ 0 := by
    rw [hid x₀ x₀' y₀ y₀' hx₀ hy₀]
    exact hT₀
  have hBy₀ : B y₀ ≠ 0 := right_ne_zero_of_mul hAB
  -- the expansion of `A`
  set a : Q → ℂ := fun q => S q y₀' / B y₀ with ha
  have hA : ∀ x x', R₁ x x' → A x = ∑ q, a q * χ q x' := by
    intro x x' hx
    have e := hid x x' y₀ y₀' hx hy₀
    rw [eq_div_of_mul_eq hBy₀ e, Finset.sum_div]
    exact Finset.sum_congr rfl fun q _ => by rw [ha]; ring
  have hsum₁ := hnorm₁ a hA
  -- comparison of coefficients at the first place
  have hcoef : ∀ y y', R₂ y y' → ∀ q, a q * B y = S q y' := by
    intro y y' hy
    have hz := hind₁ (fun q => a q * B y - S q y') fun x x' hx => by
      have e1 := hid x x' y y' hx hy
      have e2 := hA x x' hx
      have e3 : ∑ q, (a q * B y - S q y') * χ q x' =
          B y * (∑ q, a q * χ q x') - ∑ q, χ q x' * S q y' := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun q _ => by ring
      rw [e3, ← e2, ← e1]
      ring
    intro q
    exact sub_eq_zero.1 (congrFun hz q)
  -- the multiplicities of each class at the second place
  have hq : ∀ q, ∑ k, ((m q k : ℝ)) ^ 2 = ‖a q‖ ^ 2 := by
    intro q
    by_cases haq : a q = 0
    · have hz := hind₂ q (fun k => (m q k : ℂ)) fun y y' hy => by
        have := hcoef y y' hy q
        rw [haq, zero_mul] at this
        exact this.symm
      have : IsEmpty (K q) := ⟨fun k => (hm q k).ne' (by
        have hk : (m q k : ℂ) = 0 := congrFun hz k
        exact_mod_cast hk)⟩
      simp [haq]
    · have hb := hnorm₂ q (fun k => (m q k : ℂ) / a q) fun y y' hy => by
        have e := hcoef y y' hy q
        rw [mul_comm] at e
        rw [eq_div_of_mul_eq haq e, Finset.sum_div]
        exact Finset.sum_congr rfl fun k _ => by ring
      have hpos : ‖a q‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 haq)
      have hn : ∀ k, ‖(m q k : ℂ) / a q‖ ^ 2 = ((m q k : ℝ)) ^ 2 / ‖a q‖ ^ 2 := by
        intro k
        rw [norm_div, div_pow, Complex.norm_natCast]
      simp_rw [hn, ← Finset.sum_div] at hb
      exact (div_eq_one_iff_eq hpos).1 hb
  calc ∑ q, ∑ k, ((m q k : ℝ)) ^ 2 = ∑ q, ‖a q‖ ^ 2 := Finset.sum_congr rfl fun q _ => hq q
    _ = 1 := hsum₁

/-- If positive integer multiplicities have squares summing to `1`, there is exactly one
term, with multiplicity `1`. -/
theorem eq_single_of_sum_sq_multiplicity_eq_one (m : (q : Q) → K q → ℕ)
    (hm : ∀ q k, 0 < m q k) (q₀ : Q) (k₀ : K q₀)
    (h : ∑ q, ∑ k, ((m q k : ℝ)) ^ 2 = 1) :
    (∀ (q : Q) (k : K q), (⟨q, k⟩ : (q : Q) × K q) = ⟨q₀, k₀⟩) ∧ m q₀ k₀ = 1 := by
  classical
  let f : ((q : Q) × K q) → ℕ := fun p => m p.1 p.2 ^ 2
  have hsum : ∑ p, f p = 1 := by
    have h' : ((∑ p, f p : ℕ) : ℝ) = 1 := by
      rw [Nat.cast_sum, ← h, ← Finset.univ_sigma_univ, Finset.sum_sigma]
      simp [f]
    exact_mod_cast h'
  have hf : ∀ p, 1 ≤ f p := fun p => Nat.one_le_pow _ _ (hm p.1 p.2)
  have huniq : ∀ p : (q : Q) × K q, p = ⟨q₀, k₀⟩ := by
    intro p
    by_contra hp
    have hle : f p + f ⟨q₀, k₀⟩ ≤ ∑ p, f p := by
      have := Finset.sum_le_sum_of_subset (f := f)
        (Finset.subset_univ ({p, ⟨q₀, k₀⟩} : Finset ((q : Q) × K q)))
      rwa [Finset.sum_pair hp] at this
    have := hf p
    have := hf ⟨q₀, k₀⟩
    omega
  refine ⟨fun q k => huniq ⟨q, k⟩, ?_⟩
  have hone : f ⟨q₀, k₀⟩ = 1 := by
    rw [← hsum, Fintype.sum_eq_single ⟨q₀, k₀⟩ fun p hp => absurd (huniq p) hp]
  have : m q₀ k₀ ^ 2 = 1 := hone
  exact (pow_eq_one_iff.1 this).resolve_right two_ne_zero

end MultiplicityOne

end Langlands.JacquetLanglands
