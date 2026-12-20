import Langlands.Endoscopy.GenericIntertwining.ArchimedeanProduct

/-! # Epsilon reflection on archimedean blocks

This file proves `ArchimedeanProductStatement`: the reflected products
`ε(X, s) ε(X^*, 1 - s) = ∏ det(x)(-1)` for lists of complex characters and of
real blocks at self-dual Haar scales, and the evaluation `i · sgn(a)` of the
complex over real induction quotient `complexRealLambda`. These are the
archimedean cases of Tate's identity (3.6.8) and of the lambda identities
used in the proof of Lemma A.6.1 of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin,
arXiv:2410.13504v3. -/

namespace Langlands.Endoscopy.GenericIntertwining

open Langlands.LocalFactor.Archimedean

private theorem epsilon_cancel_scale (c u p q : ℂ) (χ : ℂˣ) (n : ℕ)
    (hu : u ≠ 0) (hscale : c ^ 2 * u ^ (p + q) = 1) :
    c * (χ : ℂ) * u ^ p * Complex.I ^ n *
      (c * ((χ⁻¹ : ℂˣ) : ℂ) * u ^ q * Complex.I ^ n) = (-1 : ℂ) ^ n := by
  rw [Complex.cpow_add _ _ hu] at hscale
  calc
    _ = (c ^ 2 * (u ^ p * u ^ q)) * ((χ : ℂ) * ((χ⁻¹ : ℂˣ) : ℂ)) *
        (Complex.I * Complex.I) ^ n := by rw [mul_pow]; ring
    _ = _ := by rw [hscale, Units.mul_inv, Complex.I_mul_I, one_mul, one_mul]

private theorem minus_one_weight (k : ℤ) : (-1 : ℂ) ^ k = (-1 : ℂ) ^ k.natAbs := by
  cases k with
  | ofNat n => simp
  | negSucc n => simp [zpow_negSucc, ← inv_pow]

/-- For a complex character and the self-dual scale `c = ‖a‖`, the epsilon
factor at `s` times that of the inverse character at `1 - s` is the value of
the character at `-1`. -/
theorem complexCharacter_epsilon_product (d : ComplexCharacterData) (a : ℂˣ)
    (c : NNReal) (hc : 0 < c) (h : (c : ℝ) = ‖(a : ℂ)‖) (s : ℂ) :
    d.epsilon a c hc s * d.inverse.epsilon a c hc (1 - s) = d.character (-1) := by
  have ha : (‖(a : ℂ)‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr a.ne_zero
  have hc' : (c : ℂ) = (‖(a : ℂ)‖ : ℂ) := by exact_mod_cast h
  apply Units.ext
  rw [Units.val_mul, ComplexCharacterData.coe_epsilon, ComplexCharacterData.coe_epsilon,
    ComplexCharacterData.inverse_character, d.character_eq (-1)]
  have hneg : d.inverse.weight.natAbs = d.weight.natAbs := Int.natAbs_neg _
  rw [hneg]
  simp only [Units.val_neg, Units.val_one, norm_neg, norm_one, Complex.ofReal_one, div_one,
    Complex.one_cpow, mul_one, minus_one_weight]
  apply epsilon_cancel_scale _ _ _ _ (d.character a) _ ha
  rw [hc', show 2 * (s - 1) + 2 * (1 - s - 1) = -1 + -1 by ring,
    Complex.cpow_add _ _ ha, Complex.cpow_neg_one, ← sq, ← mul_pow, mul_inv_cancel₀ ha, one_pow]

/-- For a real character and the self-dual scale `c² = |a|`, the epsilon
factor at `s` times that of the inverse character at `1 - s` is the value of
the character at `-1`. -/
theorem realCharacter_epsilon_product (d : RealCharacterData) (a : ℝˣ)
    (c : NNReal) (hc : 0 < c) (h : (c : ℝ) ^ 2 = |(a : ℝ)|) (s : ℂ) :
    d.epsilon a c hc s * d.inverse.epsilon a c hc (1 - s) = d.character (-1) := by
  have ha : ((|(a : ℝ)| : ℝ) : ℂ) ≠ 0 := by exact_mod_cast abs_ne_zero.mpr a.ne_zero
  have hc' : (c : ℂ) ^ 2 = ((|(a : ℝ)| : ℝ) : ℂ) := by exact_mod_cast h
  apply Units.ext
  rw [Units.val_mul, RealCharacterData.coe_epsilon, RealCharacterData.coe_epsilon,
    RealCharacterData.inverse_character, d.character_eq (-1)]
  simp only [Units.val_neg, Units.val_one, abs_neg, abs_one, div_one, Complex.ofReal_neg,
    Complex.ofReal_one, Complex.one_cpow, mul_one]
  apply epsilon_cancel_scale _ _ _ _ (d.character a) _ ha
  rw [hc', show s - 1 + (1 - s - 1) = -1 by ring, Complex.cpow_neg_one, mul_inv_cancel₀ ha]

private theorem norm_realToComplex (a : ℝˣ) : ‖(realToComplex a : ℂ)‖ = |(a : ℝ)| := by
  change ‖((a : ℝ) : ℂ)‖ = _
  rw [Complex.norm_real, Real.norm_eq_abs]

private theorem induction_epsilon (d : ComplexCharacterData) (a : ℝˣ)
    (c : NNReal) (hc : 0 < c) (s : ℂ) :
    d.realInducedEpsilon a c hc s = realSign a * Units.mk0 Complex.I Complex.I_ne_zero *
      d.epsilon (realToComplex a) (c ^ 2) (pow_pos hc _) s := by
  apply Units.ext
  rw [ComplexCharacterData.coe_realInducedEpsilon, Units.val_mul, Units.val_mul, coe_realSign,
    Units.val_mk0, ComplexCharacterData.coe_epsilon, norm_realToComplex, pow_succ]
  push_cast
  ring

/-- The complex over real induction quotient is `sgn(a) · i`. -/
theorem complexRealLambda_eq (a : ℝˣ) (c : NNReal) (hc : 0 < c) :
    complexRealLambda a c hc = realSign a * Units.mk0 Complex.I Complex.I_ne_zero := by
  rw [complexRealLambda, induction_epsilon, mul_div_cancel_right]

/-- The complex over real induction quotient squares to `-1`. -/
theorem complexRealLambda_sq (a : ℝˣ) (c : NNReal) (hc : 0 < c) :
    complexRealLambda a c hc ^ 2 = -1 := by
  have hsign : realSign a ^ 2 = 1 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, coe_realSign, ← Complex.ofReal_pow, div_pow, sq_abs,
      div_self (pow_ne_zero _ a.ne_zero), Complex.ofReal_one, Units.val_one]
  rw [complexRealLambda_eq, mul_pow, hsign, one_mul]
  apply Units.ext
  rw [Units.val_pow_eq_pow_val, Units.val_mk0, sq, Complex.I_mul_I, Units.val_neg, Units.val_one]

/-- The epsilon factor of a real induced block is the induction quotient times
the epsilon factor of the inducing character, taken at the image of `a` in `ℂ`
with Haar scale `c²`. -/
theorem realInduced_epsilon_eq (d : ComplexCharacterData) (a : ℝˣ)
    (c : NNReal) (hc : 0 < c) (s : ℂ) :
    d.realInducedEpsilon a c hc s = complexRealLambda a c hc *
      d.epsilon (realToComplex a) (c ^ 2) (pow_pos hc _) s := by
  rw [complexRealLambda_eq, induction_epsilon]

/-- For one real block and the self-dual scale `c² = |a|`, the epsilon factor
at `s` times that of the dual block at `1 - s` is the determinant of the block
at `-1`. -/
theorem realBlock_epsilon_product (x : RealBlock) (a : ℝˣ) (c : NNReal) (hc : 0 < c)
    (h : (c : ℝ) ^ 2 = |(a : ℝ)|) (s : ℂ) :
    x.epsilon a c hc s * (dualRealBlock x).epsilon a c hc (1 - s) = x.determinant (-1) := by
  cases x with
  | character d => exact realCharacter_epsilon_product d a c hc h s
  | induced d =>
    have h' : ((c ^ 2 : NNReal) : ℝ) = ‖(realToComplex a : ℂ)‖ := by
      rw [norm_realToComplex, NNReal.coe_pow, h]
    have hn : realToComplex (-1) = -1 := by
      apply Units.ext
      change ((((-1 : ℝˣ) : ℝ)) : ℂ) = _
      simp
    have hs : realSign (-1) = -1 := by
      apply Units.ext
      simp
    change d.realInducedEpsilon a c hc s * d.inverse.realInducedEpsilon a c hc (1 - s) =
      realSign (-1) * d.character (realToComplex (-1))
    rw [realInduced_epsilon_eq, realInduced_epsilon_eq, mul_mul_mul_comm, ← sq,
      complexRealLambda_sq, complexCharacter_epsilon_product _ _ _ _ h', hn, hs]

/-- Reflection on both lists of blocks and the quadratic induction constant. -/
theorem archimedeanProduct : ArchimedeanProductStatement := by
  refine ⟨?_, ?_, ?_⟩
  · intro ds a c hc h s
    induction ds with
    | nil => simp
    | cons d ds ih =>
      rw [List.map_cons, List.map_cons, List.prod_cons, complexEpsilon_cons, complexEpsilon_cons,
        mul_mul_mul_comm, complexCharacter_epsilon_product _ _ _ _ h, ih]
  · intro xs a c hc h s
    induction xs with
    | nil => simp
    | cons x xs ih =>
      rw [List.map_cons, List.map_cons, List.prod_cons, realEpsilon_cons, realEpsilon_cons,
        mul_mul_mul_comm, realBlock_epsilon_product _ _ _ _ h, ih]
  · intro a c hc
    refine ⟨?_, complexRealLambda_sq a c hc, ?_, fun d s => realInduced_epsilon_eq d a c hc s⟩
    · rw [complexRealLambda_eq, Units.val_mul, Units.val_mk0]
    · rw [show 4 = 2 * 2 by rfl, pow_mul, complexRealLambda_sq]
      simp

end Langlands.Endoscopy.GenericIntertwining
