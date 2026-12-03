import Langlands.Analysis.PolynomialExponentialLimitStatement
import Langlands.Global.FiniteTranslationExponentPolynomials
import Langlands.Global.AdelicExponentPolynomials

/-! # Sums and translates of polynomial exponential functions

Elementary closure properties of the classes `PE_{≤ l}(A)` of Lapid 2011, §4 (p.316)
(`Langlands.Analysis.IsPolyExpWithin`) on a real vector space `V`:

* `IsPolyExpWithin.zero`, `IsPolyExpWithin.congr`, `IsPolyExpWithin.mono_bound`: the zero
  function, pointwise equal functions and larger bounds;
* `IsPolyExpWithin.add`, `IsPolyExpWithin.finset_sum`: a sum of functions in `PE_{≤ l_i}(A)` lies
  in `PE_{≤ ∑ l_i}(A)`;
* `polynomialFunctions_comp_add`: translates of polynomial functions of degree at most `n` are
  polynomial functions of degree at most `n`;
* `IsPolyExpWithin.comp_add_const`: translation `v ↦ f(v + h)` preserves `PE_{≤ l}(A)`, since
  `P(v + h) e^{λ(v + h)} = (e^{λ(h)} P(v + h)) e^{λ(v)}`. -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Analysis

open Langlands.Global (polynomialFunctions polynomialFunctions_mono polynomialDifference
  polynomialDifference_mem polynomialDifference_eq_zero_of_mem_degree_zero)

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The zero function lies in every `PE_{≤ l}(A)`. -/
theorem IsPolyExpWithin.zero (A : Set (V →ₗ[ℝ] ℂ)) (l : ℕ) :
    IsPolyExpWithin A l (fun _ => 0) :=
  ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, fun k => k.elim0, fun k => k.elim0, by simp,
    fun _ => by simp⟩

/-- Membership in `PE_{≤ l}(A)` only depends on the values of the function. -/
theorem IsPolyExpWithin.congr {A : Set (V →ₗ[ℝ] ℂ)} {l : ℕ} {f g : V → ℂ}
    (hf : IsPolyExpWithin A l f) (hfg : ∀ v, f v = g v) : IsPolyExpWithin A l g := by
  obtain ⟨m, lam, d, P, hlam, hP, hd, hfv⟩ := hf
  exact ⟨m, lam, d, P, hlam, hP, hd, fun v => (hfg v).symm.trans (hfv v)⟩

/-- Enlarging the bound preserves `PE_{≤ l}(A)`. -/
theorem IsPolyExpWithin.mono_bound {A : Set (V →ₗ[ℝ] ℂ)} {l l' : ℕ} {f : V → ℂ}
    (hf : IsPolyExpWithin A l f) (hll' : l ≤ l') : IsPolyExpWithin A l' f := by
  obtain ⟨m, lam, d, P, hlam, hP, hd, hfv⟩ := hf
  exact ⟨m, lam, d, P, hlam, hP, hd.trans hll', hfv⟩

/-- The sum of a function in `PE_{≤ l₁}(A)` and one in `PE_{≤ l₂}(A)` lies in
`PE_{≤ l₁ + l₂}(A)`: concatenate the two presentations. -/
theorem IsPolyExpWithin.add {A : Set (V →ₗ[ℝ] ℂ)} {l₁ l₂ : ℕ} {f g : V → ℂ}
    (hf : IsPolyExpWithin A l₁ f) (hg : IsPolyExpWithin A l₂ g) :
    IsPolyExpWithin A (l₁ + l₂) (fun v => f v + g v) := by
  obtain ⟨m₁, lam₁, d₁, P₁, hlam₁, hP₁, hd₁, hfv₁⟩ := hf
  obtain ⟨m₂, lam₂, d₂, P₂, hlam₂, hP₂, hd₂, hfv₂⟩ := hg
  refine ⟨m₁ + m₂, Fin.append lam₁ lam₂, Fin.append d₁ d₂, Fin.append P₁ P₂, ?_, ?_, ?_, ?_⟩
  · intro k
    refine Fin.addCases (fun k => ?_) (fun k => ?_) k
    · rw [Fin.append_left]
      exact hlam₁ k
    · rw [Fin.append_right]
      exact hlam₂ k
  · intro k
    refine Fin.addCases (fun k => ?_) (fun k => ?_) k
    · rw [Fin.append_left, Fin.append_left]
      exact hP₁ k
    · rw [Fin.append_right, Fin.append_right]
      exact hP₂ k
  · rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    omega
  · intro v
    show f v + g v = _
    rw [Fin.sum_univ_add, hfv₁ v, hfv₂ v]
    simp only [Fin.append_left, Fin.append_right]

/-- A finite sum of functions in `PE_{≤ l}(A)` indexed by a finset `s` lies in
`PE_{≤ |s| l}(A)`. -/
theorem IsPolyExpWithin.finset_sum {ι : Type*} (s : Finset ι) {A : Set (V →ₗ[ℝ] ℂ)} {l : ℕ}
    {f : ι → V → ℂ} (hf : ∀ i ∈ s, IsPolyExpWithin A l (f i)) :
    IsPolyExpWithin A (s.card * l) (fun v => ∑ i ∈ s, f i v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsPolyExpWithin.zero A 0
  | insert a s ha ih =>
    have h₁ := hf a (Finset.mem_insert_self a s)
    have h₂ := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    refine ((h₁.add h₂).congr fun v => ?_).mono_bound ?_
    · rw [Finset.sum_insert ha]
    · rw [Finset.card_insert_of_notMem ha]
      nlinarith

/-- Translates of polynomial functions of degree at most `n` are polynomial functions of degree
at most `n`: `p(v + h) = (p(v + h) − p(v)) + p(v)`, and the difference has smaller degree. -/
theorem polynomialFunctions_comp_add {n : ℕ} (h : V) {p : V → ℂ}
    (hp : p ∈ polynomialFunctions V n) : (fun v => p (v + h)) ∈ polynomialFunctions V n := by
  cases n with
  | zero =>
    have hz := polynomialDifference_eq_zero_of_mem_degree_zero h hp
    convert hp using 1
    funext v
    have hv := congrFun hz v
    simp only [Langlands.Global.polynomialDifference_apply, Pi.zero_apply] at hv
    exact sub_eq_zero.mp hv
  | succ n =>
    have hd := polynomialFunctions_mono (Nat.le_succ n) (polynomialDifference_mem h hp)
    convert (polynomialFunctions V (n + 1)).add_mem hd hp using 1
    funext v
    simp only [Langlands.Global.polynomialDifference_apply, Pi.add_apply, sub_add_cancel]

/-- Translation preserves `PE_{≤ l}(A)`: if `f ∈ PE_{≤ l}(A)` then `v ↦ f(v + h)` lies in
`PE_{≤ l}(A)`, with the same exponents and polynomial degrees. -/
theorem IsPolyExpWithin.comp_add_const {A : Set (V →ₗ[ℝ] ℂ)} {l : ℕ} {f : V → ℂ}
    (hf : IsPolyExpWithin A l f) (h : V) : IsPolyExpWithin A l (fun v => f (v + h)) := by
  obtain ⟨m, lam, d, P, hlam, hP, hd, hfv⟩ := hf
  refine ⟨m, lam, d, fun k v => Complex.exp (lam k h) * P k (v + h), hlam, fun k => ?_, hd,
    fun v => ?_⟩
  · exact (polynomialFunctions V (d k)).smul_mem (Complex.exp (lam k h))
      (polynomialFunctions_comp_add h (hP k))
  · show f (v + h) = _
    rw [hfv (v + h)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_add, Complex.exp_add]
    ring

end Langlands.Analysis
