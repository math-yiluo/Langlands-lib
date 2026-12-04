import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! # The complement of a complex polynomial zero locus -/

noncomputable section

open Set

namespace Langlands.Analysis

variable {ι : Type*}

/-- The parametrized complex affine line taking zero to `a` and one to `b`. -/
def complexAffineLine (a b : ι → ℂ) (z : ℂ) : ι → ℂ :=
  fun i => a i + z * (b i - a i)

theorem continuous_complexAffineLine (a b : ι → ℂ) : Continuous (complexAffineLine a b) :=
  continuous_pi fun _ => continuous_const.add (continuous_id.mul continuous_const)

/-- Substitute the affine line in a multivariate complex polynomial. -/
def polynomialAlongLine (p : MvPolynomial ι ℂ) (a b : ι → ℂ) : Polynomial ℂ :=
  p.eval₂ Polynomial.C (fun i => Polynomial.C (a i) + Polynomial.X * Polynomial.C (b i - a i))

@[simp]
theorem eval_polynomialAlongLine (p : MvPolynomial ι ℂ) (a b : ι → ℂ) (z : ℂ) :
    (polynomialAlongLine p a b).eval z = p.eval (complexAffineLine a b z) := by
  rw [polynomialAlongLine, MvPolynomial.polynomial_eval_eval₂]
  have h₁ : (Polynomial.evalRingHom z).comp Polynomial.C = RingHom.id ℂ :=
    RingHom.ext fun x => by simp
  have h₂ : (fun s => Polynomial.eval z
      (Polynomial.C (a s) + Polynomial.X * Polynomial.C (b s - a s))) =
      complexAffineLine a b z := by
    funext s
    simp [complexAffineLine]
  rw [h₁, h₂]
  rfl

@[simp]
theorem complexAffineLine_zero (a b : ι → ℂ) : complexAffineLine a b 0 = a := by
  ext i
  simp [complexAffineLine]

@[simp]
theorem complexAffineLine_one (a b : ι → ℂ) : complexAffineLine a b 1 = b := by
  ext i
  simp [complexAffineLine]

/-- The nonempty complement of a polynomial zero locus in complex affine space is path connected. -/
theorem isPathConnected_polynomialNonvanishing (p : MvPolynomial ι ℂ)
    (h : ∃ a : ι → ℂ, p.eval a ≠ 0) : IsPathConnected {a | p.eval a ≠ 0} := by
  obtain ⟨a, ha⟩ := h
  refine ⟨a, ha, ?_⟩
  intro b hb
  let q := polynomialAlongLine p a b
  have hq : q ≠ 0 := by
    intro hq
    apply ha
    simpa [q] using congrArg (fun r : Polynomial ℂ => r.eval 0) hq
  let Z : Set ℂ := {z | q.IsRoot z}
  have hZ : Z.Countable := (Polynomial.finite_setOfPred_isRoot hq).countable
  have hdim : 1 < Module.rank ℝ ℂ := by rw [Complex.rank_real_complex]; norm_num
  have hpath := hZ.isPathConnected_compl_of_one_lt_rank hdim
  have h₀ : (0 : ℂ) ∈ Zᶜ := by simpa [Z, q, Polynomial.IsRoot] using ha
  have h₁ : (1 : ℂ) ∈ Zᶜ := by simpa [Z, q, Polynomial.IsRoot] using hb
  have hj := (hpath.joinedIn 0 h₀ 1 h₁).map (continuous_complexAffineLine a b).continuousOn
  simpa only [complexAffineLine_zero, complexAffineLine_one] using hj.mono (by
    rintro _ ⟨z, hz, rfl⟩
    simpa [Z, q, Polynomial.IsRoot] using hz)

/-- A nonempty polynomial nonvanishing locus is dense in complex affine space. -/
theorem dense_polynomialNonvanishing (p : MvPolynomial ι ℂ)
    (h : ∃ b : ι → ℂ, p.eval b ≠ 0) : Dense {a | p.eval a ≠ 0} := by
  obtain ⟨b, hb⟩ := h
  intro a
  let q := polynomialAlongLine p a b
  have hq : q ≠ 0 := by
    intro hq
    apply hb
    simpa [q] using congrArg (fun r : Polynomial ℂ => r.eval 1) hq
  let Z : Set ℂ := {z | q.IsRoot z}
  have hZ : Z.Countable := (Polynomial.finite_setOfPred_isRoot hq).countable
  have h₀ : (0 : ℂ) ∈ closure Zᶜ := (hZ.dense_compl ℝ) 0
  have he := mem_closure_image (continuous_complexAffineLine a b).continuousAt h₀
  rw [complexAffineLine_zero] at he
  apply closure_mono ?_ he
  rintro _ ⟨z, hz, rfl⟩
  simpa [Z, q, Polynomial.IsRoot] using hz

end Langlands.Analysis
