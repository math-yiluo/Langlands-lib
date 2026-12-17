import Langlands.Algebra.RootValuation.TwistedJacobian
import Mathlib.LinearAlgebra.Determinant

/-! # The determinant chain rule for twisted coordinates -/

set_option autoImplicit false
noncomputable section

namespace Langlands.RootValuation

open Module AffineJet MvPolynomial

/-- Differentiate a polynomial substitution with a simultaneous change of coefficients. -/
private theorem pderiv_substitution {R S I K : Type*} [CommSemiring R] [CommSemiring S]
    [Fintype I] (φ : R →+* S) (L : I → MvPolynomial K S) (p : MvPolynomial I R) (a : K) :
    pderiv a (eval₂Hom (C.comp φ) L p) =
      ∑ j, eval₂Hom (C.comp φ) L (pderiv j p) * pderiv a (L j) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    simp only [map_mul, eval₂Hom_X', pderiv_mul, hp, map_add, add_mul,
      Finset.sum_add_distrib, Finset.sum_mul]
    congr 1
    · exact Finset.sum_congr rfl fun j _ => mul_right_comm _ _ _
    · rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        simp [pderiv_X_of_ne (Ne.symm hj)]
      · simp

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
  {w : V ≃ₗ[k] V} {ζ : k} {ℓ n : ℕ}

/-- The coordinates of the linear substitution in the ramified ring. -/
private def linearForms (A : Matrix (Fin n) (Fin n) (PowerSeries k))
    (j : Fin n) : MvPolynomial (Fin n) (PowerSeries k) :=
  ∑ a, C (A j a) * X a

private theorem pderiv_linearForms (A : Matrix (Fin n) (Fin n) (PowerSeries k)) (j a : Fin n) :
    pderiv a (linearForms A j) = C (A j a) := by
  simp [linearForms, Pi.single_apply]

variable (E : TwistedBasis w ζ ℓ n) (B : Basis (Fin n) k V)

/-- Evaluating the substitution at the expanded arc gives its ordinary coordinates. -/
private theorem eval_linearForms (x : Fin n → PowerSeries k) (j : Fin n) :
    eval ((PowerSeries.expand ℓ E.period_pos.ne').toRingHom ∘ x) (linearForms (E.matrix B) j) =
      seriesCoordinates B (E.expand x) j := by
  ext r
  simp only [linearForms, map_sum, map_mul, eval_C, eval_X, Function.comp_apply,
    AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, TwistedBasis.matrix, Matrix.of_apply,
    mul_assoc, PowerSeries.coeff_C_mul, seriesCoordinates, PowerSeries.coeff_mk,
    TwistedBasis.expand, Finsupp.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro a _
  split_ifs with hs
  · conv_lhs => rw [← Nat.mod_add_div r ℓ, ← hs, Nat.add_comm]
    rw [PowerSeries.coeff_X_pow_mul, PowerSeries.coeff_expand_mul]
    simp [mul_comm]
  · have hz : PowerSeries.coeff r (PowerSeries.X ^ (E.shift a).val *
        PowerSeries.expand ℓ E.period_pos.ne' (x a)) = 0 := by
      rw [PowerSeries.coeff_X_pow_mul']
      split
      · apply PowerSeries.coeff_expand_of_not_dvd
        rintro ⟨m, hm⟩
        have hr : r = (E.shift a).val + ℓ * m := by omega
        apply hs
        rw [hr, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (E.shift a).isLt]
      · rfl
    simp [hz]

/-- The shifts contribute the whole order, since the constant matrix changes bases. -/
private theorem order_matrix_det :
    (E.matrix B).det.order = ↑(∑ i, (E.shift i).val) := by
  let A := B.toMatrix E.basis
  let v := fun i => (PowerSeries.X : PowerSeries k) ^ (E.shift i).val
  have h : E.matrix B = Matrix.of fun i j => v j * (PowerSeries.C.mapMatrix A) i j := by
    apply Matrix.ext
    intro i j
    exact mul_comm (PowerSeries.C (A i j)) (v j)
  have hu : IsUnit A.det := B.isUnit_det E.basis
  rw [h, Matrix.det_mul_row, ← RingHom.map_det, PowerSeries.order_mul,
    PowerSeries.order_zero_of_isUnit (hu.map PowerSeries.C), add_zero]
  dsimp only [v]
  rw [Finset.prod_pow_eq_pow_sum, PowerSeries.order_X_pow]

/-- Gradients form rows, so the substitution matrix occurs on the right. -/
private theorem expanded_jacobian (f : Fin n → MvPolynomial (Fin n) k)
    (g : Fin n → MvPolynomial (Fin n) (PowerSeries k)) (hg : E.IsTwist B f g)
    (x : Fin n → PowerSeries k) :
    (PowerSeries.expand ℓ E.period_pos.ne').toRingHom.mapMatrix (jacobianAt g x) =
      (eval₂Hom PowerSeries.C (seriesCoordinates B (E.expand x))).mapMatrix (jacobian f) *
        E.matrix B := by
  apply Matrix.ext
  intro i a
  rw [Matrix.mul_apply]
  change (PowerSeries.expand ℓ E.period_pos.ne').toRingHom (eval x (pderiv a (g i))) =
    ∑ j, eval₂Hom PowerSeries.C (seriesCoordinates B (E.expand x)) (pderiv j (f i)) *
      E.matrix B j a
  rw [map_eval, ← pderiv_map, hg i]
  let y := (PowerSeries.expand ℓ E.period_pos.ne').toRingHom ∘ x
  change eval y (pderiv a (eval₂Hom (C.comp PowerSeries.C) (linearForms (E.matrix B)) (f i))) = _
  rw [pderiv_substitution, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_mul, pderiv_linearForms, eval_C, map_eval₂Hom]
  congr 1
  refine eval₂Hom_congr ?_ ?_ rfl
  · ext c
    simp
  · exact funext (eval_linearForms E B x)

/-- Expansion factors the Jacobian determinant into the split determinant and the
basis determinant. The order formula holds even if the split determinant vanishes. -/
theorem twistedChainRule : TwistedChainRuleStatement := by
  intro k V _ _ _ w ζ ℓ n E B f g hg x J
  have hdet : PowerSeries.expand ℓ E.period_pos.ne' (jacobianAt g x).det =
      J * (E.matrix B).det := by
    change (PowerSeries.expand ℓ E.period_pos.ne').toRingHom (jacobianAt g x).det =
      eval₂Hom PowerSeries.C (seriesCoordinates B (E.expand x)) (jacobian f).det *
        (E.matrix B).det
    rw [RingHom.map_det, expanded_jacobian E B f g hg x, Matrix.det_mul, RingHom.map_det]
  refine ⟨hdet, ?_⟩
  rw [jacobianOrder, ← PowerSeries.order_expand ℓ E.period_pos.ne', hdet,
    PowerSeries.order_mul, order_matrix_det]

end Langlands.RootValuation
