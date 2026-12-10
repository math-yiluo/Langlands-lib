import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Lagrange

/-! # Polynomial dependence of coefficients on the base of an affine line -/

set_option autoImplicit false

open Polynomial

namespace Langlands.Analysis

universe u v

/-- In a polynomial evaluated along an affine line with fixed direction, every coefficient
is a polynomial in the parameters of the affine base, of at most the original total degree. -/
def AffineLineCoefficientPolynomialStatement : Prop :=
  ∀ {ι : Type u} {κ : Type v} (p : MvPolynomial ι ℂ)
    (a : ι → MvPolynomial κ ℂ) (b : ι → ℂ) (d : ℕ),
    (∀ i, (a i).totalDegree ≤ 1) →
    ∃ q : MvPolynomial κ ℂ, q.totalDegree ≤ p.totalDegree ∧ ∀ z : κ → ℂ,
      q.eval z = (p.eval₂ C (fun i => C ((a i).eval z) + C (b i) * Polynomial.X)).coeff d

theorem affineLineCoefficientPolynomial : AffineLineCoefficientPolynomialStatement.{u, v} := by
  intro ι κ p a b d ha
  let node (k : Fin (p.totalDegree + 1)) : ℂ := k.val
  let weight (k : Fin (p.totalDegree + 1)) := (Lagrange.basis Finset.univ node k).coeff d
  let sample (k : Fin (p.totalDegree + 1)) :=
    p.eval₂ MvPolynomial.C fun i => a i + MvPolynomial.C (b i * node k)
  have hnode : Function.Injective node := by
    intro j k hjk
    apply Fin.ext
    change (j.val : ℂ) = (k.val : ℂ) at hjk
    exact_mod_cast hjk
  have hsample (k : Fin (p.totalDegree + 1)) : (sample k).totalDegree ≤ p.totalDegree := by
    unfold sample
    rw [MvPolynomial.eval₂_eq]
    refine MvPolynomial.totalDegree_finsetSum_le fun m hm => ?_
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
    refine (Finset.sum_le_sum fun i _ => ?_).trans (MvPolynomial.le_totalDegree hm)
    calc
      _ ≤ m i * (a i + MvPolynomial.C (b i * node k)).totalDegree :=
        MvPolynomial.totalDegree_pow _ _
      _ ≤ m i * 1 := Nat.mul_le_mul_left _ ((MvPolynomial.totalDegree_add _ _).trans
        (by simpa only [MvPolynomial.totalDegree_C, max_zero] using ha i))
      _ = m i := Nat.mul_one _
  refine ⟨∑ k, MvPolynomial.C (weight k) * sample k, ?_, ?_⟩
  · refine MvPolynomial.totalDegree_finsetSum_le fun k _ => ?_
    exact (MvPolynomial.totalDegree_mul _ _).trans (by simpa only
      [MvPolynomial.totalDegree_C, zero_add] using hsample k)
  intro z
  let f : ℂ[X] := p.eval₂ C fun i => C ((a i).eval z) + C (b i) * Polynomial.X
  have hdegree : f.natDegree ≤ p.totalDegree := by
    unfold f
    rw [MvPolynomial.eval₂_eq]
    refine natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
    refine (natDegree_C_mul_le _ _).trans ((natDegree_prod_le _ _).trans ?_)
    refine (Finset.sum_le_sum fun i _ => ?_).trans (MvPolynomial.le_totalDegree hm)
    calc
      _ ≤ m i * 1 := by
        apply natDegree_pow_le_of_le
        rw [natDegree_C_add]
        exact (natDegree_C_mul_le _ _).trans natDegree_X_le
      _ = m i := Nat.mul_one _
  have heval (k : Fin (p.totalDegree + 1)) : (sample k).eval z = f.eval (node k) := by
    change (MvPolynomial.eval₂Hom (RingHom.id ℂ) z) (MvPolynomial.eval₂Hom MvPolynomial.C _ p) =
      (Polynomial.evalRingHom (node k)) (MvPolynomial.eval₂Hom C _ p)
    rw [MvPolynomial.map_eval₂Hom, MvPolynomial.map_eval₂Hom]
    have h₁ : (MvPolynomial.eval₂Hom (RingHom.id ℂ) z).comp MvPolynomial.C = RingHom.id ℂ :=
      RingHom.ext fun c => by simp
    have h₂ : (Polynomial.evalRingHom (node k)).comp C = RingHom.id ℂ :=
      RingHom.ext fun _ => eval_C
    simp only [h₁, h₂, map_add, map_mul, MvPolynomial.eval₂Hom_C,
      RingHom.id_apply, Polynomial.coe_evalRingHom, eval_C, eval_X, MvPolynomial.eval]
  have hlt : f.degree < (Finset.univ : Finset (Fin (p.totalDegree + 1))).card := by
    simpa using (natDegree_le_iff_degree_le.mp hdegree).trans_lt
      (show (p.totalDegree : WithBot ℕ) < ((p.totalDegree + 1 : ℕ) : WithBot ℕ) by
        exact_mod_cast p.totalDegree.lt_succ_self)
  have hinterp := congrArg (fun g : ℂ[X] => g.coeff d) (Lagrange.eq_interpolate hnode.injOn hlt)
  change _ = f.coeff d
  rw [hinterp]
  simp only [Lagrange.interpolate_apply, finsetSum_coeff, coeff_C_mul, map_sum, map_mul,
    MvPolynomial.eval_C, heval, weight, mul_comm]

end Langlands.Analysis
