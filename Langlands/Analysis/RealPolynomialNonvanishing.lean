import Langlands.Analysis.ComplexPolynomialNonvanishing
import Mathlib.Algebra.MvPolynomial.Funext

/-! # Real points of complex polynomial nonvanishing loci -/

open Set

set_option autoImplicit false

namespace Langlands.Analysis

/-- Every nonzero complex polynomial in several variables is nonzero on a dense
subset of real coordinate vectors. -/
def DenseRealPolynomialNonvanishingStatement : Prop :=
  ∀ {ι : Type*} (p : MvPolynomial ι ℂ), p ≠ 0 →
    Dense {a : ι → ℝ | p.eval (fun i => (a i : ℂ)) ≠ 0}

theorem dense_realPolynomialNonvanishing : DenseRealPolynomialNonvanishingStatement := by
  classical
  intro ι p hp
  obtain ⟨b, hb⟩ : ∃ b : ι → ℝ, p.eval (fun i => (b i : ℂ)) ≠ 0 := by
    by_contra! h
    apply hp
    refine MvPolynomial.funext_set (fun _ => Set.range Complex.ofReal)
      (fun _ => Set.infinite_range_of_injective Complex.ofReal_injective) ?_
    intro x hx
    choose b hb using fun i => hx i (Set.mem_univ i)
    rw [← show (fun i => (b i : ℂ)) = x from funext hb, h b, map_zero]
  intro a
  let g (t : ℝ) (i : ι) : ℝ := a i + t * (b i - a i)
  let q := polynomialAlongLine p (fun i => (a i : ℂ)) (fun i => (b i : ℂ))
  have hg : Continuous g := continuous_pi fun _ => continuous_const.add (continuous_id.mul_const _)
  have hg₀ : g 0 = a := by
    ext i
    simp [g]
  have hq : q ≠ 0 := by
    intro hz
    exact hb (by simpa [q] using congrArg (Polynomial.eval (1 : ℂ)) hz)
  let Z : Set ℝ := Complex.ofReal ⁻¹' {z | q.IsRoot z}
  have hZ : Z.Countable :=
    (Polynomial.finite_setOfPred_isRoot hq).countable.preimage Complex.ofReal_injective
  have hclosure := mem_closure_image hg.continuousAt ((hZ.dense_compl ℝ) 0)
  rw [hg₀] at hclosure
  refine closure_mono ?_ hclosure
  rintro _ ⟨t, ht, rfl⟩
  change q.eval (t : ℂ) ≠ 0 at ht
  rw [eval_polynomialAlongLine] at ht
  have hcast : (fun i => (g t i : ℂ)) =
      complexAffineLine (fun i => (a i : ℂ)) (fun i => (b i : ℂ)) (t : ℂ) := by
    funext i
    simp [g, complexAffineLine]
  change p.eval (fun i => (g t i : ℂ)) ≠ 0
  rwa [hcast]

end Langlands.Analysis
