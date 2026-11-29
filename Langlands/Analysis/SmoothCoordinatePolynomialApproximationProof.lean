import Langlands.Analysis.SmoothCoordinatePolynomialApproximationStatement
import Langlands.Analysis.SmoothCoordinateFourier
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Algebra.Polynomial.Eval.Degree

/-! # Polynomial approximation from finite Fourier boxes -/

noncomputable section

open scoped ComplexConjugate

set_option autoImplicit false

namespace Langlands.Analysis

open Langlands.HarmonicAnalysis.TorusFourier

universe u v

section Polynomial

variable {J : Type u} [Fintype J] [DecidableEq J]

private def reflectCoordinates (s : J → Bool) (z : J → Circle) : J → Circle :=
  fun j => if s j then z j else (z j)⁻¹

omit [Fintype J] [DecidableEq J] in
private theorem cosineCoordinates_reflect (r : ℝ) (s : J → Bool) (z : J → Circle) :
    cosineCoordinates r (reflectCoordinates s z) = cosineCoordinates r z := by
  funext j
  unfold reflectCoordinates cosineCoordinates
  cases h : s j <;> simp [h]

private theorem average_reflectedCharacter (a : J → ℤ) (z : J → Circle) :
    ((Fintype.card (J → Bool) : ℂ)⁻¹) * ∑ s : J → Bool, conj (torusCharacter a (reflectCoordinates s z)) =
      ∏ j, ((((z j ^ a j : Circle) : ℂ).re) : ℂ) := by
  let b (j : J) (s : Bool) : ℂ := conj (((if s then z j else (z j)⁻¹) ^ a j : Circle) : ℂ)
  have h (s : J → Bool) : conj (torusCharacter a (reflectCoordinates s z)) = ∏ j, b j (s j) := by
    rw [torusCharacter, map_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Circle.coe_zpow]
    rfl
  have hb (j : J) : ∑ s : Bool, b j s = 2 * ((((z j ^ a j : Circle) : ℂ).re) : ℂ) := by
    rw [Fintype.sum_bool]
    simp only [b, Bool.false_eq_true, ite_true, ite_false, inv_zpow, Circle.coe_inv_eq_conj,
      Complex.conj_conj]
    rw [add_comm, Complex.add_conj, Complex.ofReal_mul, Complex.ofReal_ofNat]
  have hcard : (Fintype.card (J → Bool) : ℂ) = (2 : ℂ) ^ Fintype.card J := by
    simp only [Fintype.card_fun, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat]
  simp_rw [h]
  rw [← Fintype.prod_sum]
  simp_rw [hb, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  rw [hcard, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ (by norm_num)), one_mul]

private def coordinateChebyshev (r : ℝ) (j : J) (k : ℤ) : MvPolynomial J ℂ :=
  (Polynomial.Chebyshev.T ℂ k).eval₂ MvPolynomial.C (MvPolynomial.C ((r : ℂ)⁻¹) * MvPolynomial.X j)

omit [Fintype J] [DecidableEq J] in
private theorem coordinateChebyshev_degree (r : ℝ) (j : J) (k : ℤ) :
    (coordinateChebyshev r j k).totalDegree ≤ k.natAbs := by
  classical
  rw [coordinateChebyshev, Polynomial.eval₂_eq_sum_range, Polynomial.Chebyshev.natDegree_T]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le_iff.mpr fun i hi => ?_)
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  have hd : (MvPolynomial.C ((r : ℂ)⁻¹) * (MvPolynomial.X j : MvPolynomial J ℂ)).totalDegree ≤ 1 :=
    (MvPolynomial.totalDegree_mul _ _).trans (by simp [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X])
  exact (MvPolynomial.totalDegree_pow _ _).trans
    ((Nat.mul_le_mul_left _ hd).trans (by simpa using Nat.le_of_lt_succ (Finset.mem_range.mp hi)))

private def circlePoint (r : ℝ) (x : J → ℝ) : J → Circle :=
  fun j => Circle.exp (Real.arccos (x j / r))

omit [Fintype J] [DecidableEq J] in
private theorem cosineCoordinates_circlePoint (r : ℝ) (hr : 0 < r) (x : J → ℝ)
    (hx : ∀ j, |x j| ≤ r) : cosineCoordinates r (circlePoint r x) = x := by
  funext j
  have h := abs_le.mp (hx j)
  have h₁ : -1 ≤ x j / r := (le_div_iff₀ hr).2 (by simpa using h.1)
  have h₂ : x j / r ≤ 1 := (div_le_one hr).2 h.2
  simp only [cosineCoordinates, circlePoint, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
    Real.cos_arccos h₁ h₂]
  field_simp

omit [Fintype J] [DecidableEq J] in
private theorem coordinateChebyshev_eval (r : ℝ) (hr : 0 < r)
    (x : J → ℝ) (hx : ∀ j, |x j| ≤ r) (j : J) (k : ℤ) :
    (coordinateChebyshev r j k).eval (fun i => (x i : ℂ)) =
      ((((circlePoint r x j ^ k : Circle) : ℂ).re) : ℂ) := by
  let e := MvPolynomial.eval (fun i => (x i : ℂ))
  have hC : e.comp (MvPolynomial.C : ℂ →+* MvPolynomial J ℂ) = RingHom.id ℂ := by
    ext c
    exact MvPolynomial.eval_C _
  have he : e (MvPolynomial.C ((r : ℂ)⁻¹) * MvPolynomial.X j) = ((x j / r : ℝ) : ℂ) := by
    simp only [e, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, Complex.ofReal_div]
    rw [div_eq_mul_inv, mul_comm]
  change e ((Polynomial.Chebyshev.T ℂ k).eval₂ MvPolynomial.C
    (MvPolynomial.C ((r : ℂ)⁻¹) * MvPolynomial.X j)) = _
  rw [Polynomial.hom_eval₂, hC, he, Polynomial.eval₂_id]
  let θ := Real.arccos (x j / r)
  have h := abs_le.mp (hx j)
  have h₁ : -1 ≤ x j / r := (le_div_iff₀ hr).2 (by simpa using h.1)
  have h₂ : x j / r ≤ 1 := (div_le_one hr).2 h.2
  change (Polynomial.Chebyshev.T ℂ k).eval ((x j / r : ℝ) : ℂ) =
    ((((Circle.exp θ ^ k : Circle) : ℂ).re) : ℂ)
  have hcos : Real.cos θ = x j / r := Real.cos_arccos h₁ h₂
  rw [← hcos, Complex.ofReal_cos, Polynomial.Chebyshev.T_complex_cos,
    ← Circle.exp_intCast_mul, Circle.coe_exp,
    Complex.exp_ofReal_mul_I_re, Complex.ofReal_cos, Complex.ofReal_mul, Complex.ofReal_intCast]

private def polynomialFourierBox (r : ℝ) (c : (J → ℤ) → ℂ) (m : ℕ) : MvPolynomial J ℂ :=
  ∑ a ∈ coordinateFrequencyBox m, MvPolynomial.C (c a) * ∏ j, coordinateChebyshev r j (a j)

private theorem polynomialFourierBox_degree (r : ℝ) (c : (J → ℤ) → ℂ) (m : ℕ) :
    (polynomialFourierBox r c m).totalDegree ≤ Fintype.card J * m := by
  unfold polynomialFourierBox
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le_iff.mpr fun a ha => ?_)
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  calc
    ∑ j, (coordinateChebyshev r j (a j)).totalDegree ≤ ∑ _ : J, m := by
      refine Finset.sum_le_sum fun j _ => (coordinateChebyshev_degree r j _).trans ?_
      have hj := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp ha j)
      have habs : |a j| ≤ (m : ℤ) := abs_le.mpr hj
      exact_mod_cast (show ((a j).natAbs : ℤ) ≤ (m : ℤ) by rwa [Int.natCast_natAbs])
    _ = _ := by simp

private theorem polynomialFourierBox_eval (r : ℝ) (hr : 0 < r) (c : (J → ℤ) → ℂ)
    (m : ℕ) (x : J → ℝ) (hx : ∀ j, |x j| ≤ r) :
    (polynomialFourierBox r c m).eval (fun i => (x i : ℂ)) =
      ((Fintype.card (J → Bool) : ℂ)⁻¹) * ∑ s : J → Bool,
        ∑ a ∈ coordinateFrequencyBox m, c a * conj (torusCharacter a (reflectCoordinates s (circlePoint r x))) := by
  simp only [polynomialFourierBox, map_sum, map_mul, map_prod, MvPolynomial.eval_C,
    coordinateChebyshev_eval r hr x hx]
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum, ← mul_assoc]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← average_reflectedCharacter]
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => ?_
  ring

private theorem norm_sub_mean_le {I : Type*} [Fintype I] [Nonempty I] (z : ℂ)
    (c : I → ℂ) (δ : ℝ) (h : ∀ i, ‖z - c i‖ ≤ δ) :
    ‖z - ((Fintype.card I : ℂ)⁻¹) * ∑ i, c i‖ ≤ δ := by
  have hcard : (Fintype.card I : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h₀ : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  have he : z - ((Fintype.card I : ℂ)⁻¹) * ∑ i, c i =
      ((Fintype.card I : ℂ)⁻¹) * ∑ i, (z - c i) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
  rw [he, norm_mul, norm_inv, Complex.norm_natCast]
  calc
    ((Fintype.card I : ℝ)⁻¹) * ‖∑ i, (z - c i)‖ ≤
        ((Fintype.card I : ℝ)⁻¹) * ∑ i, ‖z - c i‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr h₀.le)
    _ ≤ ((Fintype.card I : ℝ)⁻¹) * ∑ _ : I, δ :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => h i) (inv_nonneg.mpr h₀.le)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ h₀.ne', one_mul]

end Polynomial

/-- Fourier truncation on the cosine cover yields rapid approximation by coordinate polynomials. -/
theorem smoothCoordinatePolynomialApproximation : SmoothCoordinatePolynomialApproximationStatement.{u, v} := by
  classical
  intro J _ Y _ _ S hS r hr F hF q
  obtain ⟨C, hC, c, hc⟩ := exists_uniformFourierBoxApproximation S hS r F hF q
  refine ⟨C, hC, fun m y => polynomialFourierBox r (c y) m,
    fun m y => polynomialFourierBox_degree r (c y) m, fun m y hy x hx => ?_⟩
  rw [polynomialFourierBox_eval r hr (c y) m x hx]
  apply norm_sub_mean_le
  intro s
  simpa only [cosineCoordinates_reflect, cosineCoordinates_circlePoint r hr x hx] using
    hc m y hy (reflectCoordinates s (circlePoint r x))

end Langlands.Analysis
