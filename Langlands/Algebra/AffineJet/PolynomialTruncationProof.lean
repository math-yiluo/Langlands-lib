import Langlands.Algebra.AffineJet
import Mathlib.Algebra.Ring.Divisibility.Basic

/-! # Polynomial evaluation commutes with affine jet truncation -/

namespace Langlands.AffineJet

variable {k K J I : Type*} [CommRing k] [CommRing K]

private theorem eval₂_congr_dvd (φ : k →+* K) (d : K) {x y : J → K}
    (h : ∀ j, d ∣ x j - y j) (p : MvPolynomial J k) :
    d ∣ MvPolynomial.eval₂ φ x p - MvPolynomial.eval₂ φ y p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    rw [MvPolynomial.eval₂_add, MvPolynomial.eval₂_add, add_sub_add_comm]
    exact dvd_add hp hq
  | mul_X p j hp =>
    rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X,
      MvPolynomial.eval₂_X]
    exact dvd_mul_sub_mul hp (h j)

private theorem eval_jetPolynomials (N : ℕ) (f : I → MvPolynomial J (PowerSeries k))
    (φ : k →+* K) (x : J → PowerSeries K) (i : I × Fin N) :
    MvPolynomial.eval₂ φ (truncate N x) (jetPolynomials N f i) =
      truncate N (evalArc (fun a => MvPolynomial.map (PowerSeries.map φ) (f a)) x) i := by
  let e := MvPolynomial.eval₂Hom φ (truncate N x)
  have hφ : (PowerSeries.map e).comp (PowerSeries.map MvPolynomial.C) = PowerSeries.map φ := by
    rw [← PowerSeries.map_comp]
    exact congrArg PowerSeries.map (RingHom.ext fun a => MvPolynomial.eval₂Hom_C _ _ a)
  have hx (j : J) : PowerSeries.X ^ N ∣
      (PowerSeries.map e ∘ lift MvPolynomial.X) j - x j := by
    apply PowerSeries.X_pow_dvd_iff.mpr
    intro m hm
    simp only [map_sub, Function.comp_apply, PowerSeries.coeff_map, lift,
      PowerSeries.coeff_mk, dite_eq_left hm, e, MvPolynomial.eval₂Hom_X', truncate, sub_self]
  change PowerSeries.coeff i.2.val (PowerSeries.map e (MvPolynomial.eval (lift MvPolynomial.X)
    (MvPolynomial.map (PowerSeries.map MvPolynomial.C) (f i.1)))) =
    PowerSeries.coeff i.2.val (MvPolynomial.eval x (MvPolynomial.map (PowerSeries.map φ) (f i.1)))
  rw [MvPolynomial.eval_map, MvPolynomial.eval_map, MvPolynomial.eval₂_comp_left, hφ]
  rw [← sub_eq_zero, ← map_sub]
  exact PowerSeries.X_pow_dvd_iff.mp
    (eval₂_congr_dvd (PowerSeries.map φ) _ hx (f i.1)) _ i.2.isLt

/-- Universal jet polynomials compute the truncation of evaluation over every coefficient ring. -/
theorem polynomialTruncation : PolynomialTruncationStatement := by
  intro k J I _ N f
  refine ⟨?_, fun _ _ => eval_jetPolynomials N f⟩
  intro x
  funext i
  have hid : PowerSeries.map (RingHom.id k) = RingHom.id (PowerSeries k) := rfl
  simpa only [MvPolynomial.eval₂_id, hid, MvPolynomial.map_id, evalJet] using
    eval_jetPolynomials N f (RingHom.id k) x i

end Langlands.AffineJet
