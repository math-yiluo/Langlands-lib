import Langlands.Representation.GodementJacquet.RectangularDeterminantTestFamily
import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointSegmentPairScalars
import Langlands.Representation.NormalizedIntertwining.Archimedean.RefinedIntertwiningAtPointReduction

/-!
# Determinant weights for a pair of character segments

The determinant test contributes the inverse relative inducing character and
the inverse change-of-variables power. Its Gamma normalizer is the boundary
product for the two segments when the lower block is the smaller one.
-/

noncomputable section

set_option autoImplicit false

open scoped NNReal

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.Archimedean Langlands.GeneralLinear Langlands.GodementJacquet
open Langlands.LocalFactor Langlands.LocalFactor.Archimedean
open Langlands.Global.RankinSelbergGlobal.RealLocalJacquet
open Langlands.Global.RankinSelbergGlobal.ComplexTateProduct
open Complex (Gammaℝ)

/-- Multiply a character on field units by a power of the normalized absolute value. -/
def twistUnitCharacter {K : Type} [RCLike K] (p : Kˣ →* ℂˣ) (s : ℂ) : Kˣ →* ℂˣ :=
  p * Shahidi.complexPower (normalizedAbsUnits K) s

theorem twistUnitCharacter_apply {K : Type} [RCLike K]
    (p : Kˣ →* ℂˣ) (s : ℂ) (a : Kˣ) :
    (twistUnitCharacter p s a : ℂ) =
      (p a : ℂ) * (((normalizedAbsUnits K a : ℝ≥0) : ℝ) : ℂ) ^ s := rfl

/-- Additive determinant exponent for two centered character segments with
lengths `r + 1` and `t + 1`. The parameter `u` includes the difference of the
exponents of the two characters. -/
def segmentPairDeterminantExponent (r t : ℕ) (u : ℂ) : ℂ :=
  u - ((r : ℂ) + (t : ℂ)) / 2 - 1

private theorem cancelDeterminantWeight (a p q : ℂ) (ha : a ≠ 0) (hp : p ≠ 0) (hq : q ≠ 0)
    (n : ℕ) (x y : ℂ) :
    a ^ n * ((q * a ^ y) / (p * a ^ x) * ((p / q) * a ^ (x - y - (n : ℂ)))) = 1 := by
  have hpow (z : ℂ) : a ^ z ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl ha)
  rw [← Complex.cpow_natCast, sub_sub, Complex.cpow_sub _ _ ha, Complex.cpow_add _ _ ha]
  field_simp [hp, hq, hpow]

/-- The test weight cancels the quotient of the two inducing characters and
the positive determinant power from rectangular substitution. If the lower
block is no larger than the upper block, the test normalizer gives precisely
the reciprocal boundary product. -/
def SegmentPairDeterminantWeightsFor {K : Type} [RCLike K] (χ : K →*₀ ℝ≥0)
    (w : (b : ℕ) → ℂ → Matrix (Fin b) (Fin b) K → ℂ) (N : ℕ → ℂ → ℂ)
    (p q : Kˣ →* ℂˣ) (shift : ℂ) (D : ℂ → ℂ) : Prop :=
  (∀ (r t : ℕ) (x y : ℂ) (A : GeneralLinear (t + 1) K),
    let z := segmentPairDeterminantExponent r t (x - y + shift)
    let α := twistUnitCharacter p (x + ((t : ℂ) + 1) / 2)
    let β := twistUnitCharacter q (y - ((r : ℂ) + 1) / 2)
    (↑(χ A.val.det ^ (t + 1 + (r + 1))) : ℂ) *
      (((β (determinant A) : ℂ) / (α (determinant A) : ℂ)) * w (t + 1) z A.val) = 1) ∧
  ∀ (r t : ℕ), t ≤ r → ∀ u,
    N (t + 1) (segmentPairDeterminantExponent r t (u + shift)) = segmentPairRegularizer D r t u

/-- The real sign and complex angular versions of the determinant weight
calculation for two character segments. -/
def SegmentPairDeterminantWeightsStatement : Prop :=
  (∀ p q : RealCharacterData,
    let d := p.mul q.inverse
    SegmentPairDeterminantWeightsFor (K := ℝ) nnnormHom
      (fun _ z A => realDeterminantWeight d.parity z A)
      (fun b z => ∏ j : Fin b, (Gammaℝ (z + ((j : ℕ) : ℂ) + 1 + (d.parity.val : ℂ)))⁻¹)
      p.character.toMonoidHom q.character.toMonoidHom (p.exponent - q.exponent)
      (realPairKernel (.character p) (.character q))) ∧
  (∀ p q : ComplexCharacterData,
    let d := p.mul q.inverse
    SegmentPairDeterminantWeightsFor (K := ℂ) complexAbsHom
      (fun _ z A => additiveWeight d.weight (z + 1) A.det)
      (fun b z => ∏ j : Fin b, gammaNormalizer d.weight (z + ((j : ℕ) : ℂ) + 1))
      p.character.toMonoidHom q.character.toMonoidHom (p.exponent - q.exponent)
      (complexPairKernel p q))

private theorem realWeight (p q : RealCharacterData) (r t : ℕ) (x y : ℂ)
    (A : GeneralLinear (t + 1) ℝ) :
    let d := p.mul q.inverse
    let a := determinant A
    let c : ℂ := (|A.val.det| : ℝ)
    realDeterminantWeight d.parity
        (segmentPairDeterminantExponent r t (x - y + (p.exponent - q.exponent))) A.val =
      ((p.character a : ℂ) / (q.character a : ℂ)) *
        c ^ ((x + ((t : ℂ) + 1) / 2) - (y - ((r : ℂ) + 1) / 2) - ((t + 1 + (r + 1) : ℕ) : ℂ)) := by
  dsimp only
  let d := p.mul q.inverse
  have ha : A.val.det ≠ 0 := (determinant A).ne_zero
  have hc : ((|A.val.det| : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (abs_ne_zero.mpr ha)
  have hexp : segmentPairDeterminantExponent r t (x - y + (p.exponent - q.exponent)) =
      d.exponent +
        ((x + ((t : ℂ) + 1) / 2) - (y - ((r : ℂ) + 1) / 2) - ((t + 1 + (r + 1) : ℕ) : ℂ)) := by
    simp only [segmentPairDeterminantExponent, d, RealCharacterData.mul, RealCharacterData.inverse,
      Nat.cast_add, Nat.cast_one]
    ring
  have hquot :
      (d.character (determinant A) : ℂ) =
        (p.character (determinant A) : ℂ) / (q.character (determinant A) : ℂ) := by
    change (↑(p.character (determinant A) * (q.character (determinant A))⁻¹) : ℂ) = _
    rw [Units.val_mul, Units.val_inv_eq_inv_val, div_eq_mul_inv]
  rw [realDeterminantWeight, ite_eq_right ha, RealJacquetFrobenius.charFun, hexp,
    Complex.cpow_add _ _ hc, ← mul_assoc, ← hquot, d.character_eq]
  rfl

private theorem complexWeight (p q : ComplexCharacterData) (r t : ℕ) (x y : ℂ)
    (A : GeneralLinear (t + 1) ℂ) :
    let d := p.mul q.inverse
    let a := determinant A
    let c : ℂ := (‖A.val.det‖ ^ 2 : ℝ)
    additiveWeight d.weight
        (segmentPairDeterminantExponent r t (x - y + (p.exponent - q.exponent)) + 1) A.val.det =
      ((p.character a : ℂ) / (q.character a : ℂ)) *
        c ^ ((x + ((t : ℂ) + 1) / 2) - (y - ((r : ℂ) + 1) / 2) - ((t + 1 + (r + 1) : ℕ) : ℂ)) := by
  dsimp only
  let d := p.mul q.inverse
  have ha : A.val.det ≠ 0 := (determinant A).ne_zero
  have hc : (‖A.val.det‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr ha)
  have hexp : 2 * (segmentPairDeterminantExponent r t (x - y + (p.exponent - q.exponent)) + 1) - 2 =
      2 * d.exponent +
        2 * ((x + ((t : ℂ) + 1) / 2) - (y - ((r : ℂ) + 1) / 2) - ((t + 1 + (r + 1) : ℕ) : ℂ)) := by
    simp only [segmentPairDeterminantExponent, d, ComplexCharacterData.mul,
      ComplexCharacterData.inverse, Nat.cast_add, Nat.cast_one]
    ring
  have hquot :
      (d.character (determinant A) : ℂ) =
        (p.character (determinant A) : ℂ) / (q.character (determinant A) : ℂ) := by
    change (↑(p.character (determinant A) * (q.character (determinant A))⁻¹) : ℂ) = _
    rw [Units.val_mul, Units.val_inv_eq_inv_val, div_eq_mul_inv]
  have harg : ((‖A.val.det‖ : ℝ) : ℂ).arg = 0 :=
    Complex.arg_ofReal_of_nonneg (norm_nonneg _)
  have hpower (s : ℂ) : (‖A.val.det‖ : ℂ) ^ (2 * s) = (↑(‖A.val.det‖ ^ 2 : ℝ) : ℂ) ^ s := by
    rw [Complex.cpow_ofNat_mul'
      (by rw [harg, mul_zero]; exact neg_lt_zero.mpr Real.pi_pos)
      (by rw [harg, mul_zero]; exact Real.pi_pos.le), ← Complex.ofReal_pow]
  rw [additiveWeight, ite_eq_right ha, hexp, Complex.cpow_add _ _ hc, ← mul_assoc,
    ← hquot, d.character_eq]
  rw [hpower ((x + ((t : ℂ) + 1) / 2) - (y - ((r : ℂ) + 1) / 2) - ((t + 1 + (r + 1) : ℕ) : ℂ))]
  rfl

set_option maxHeartbeats 1300000 in
theorem segmentPairDeterminantWeights : SegmentPairDeterminantWeightsStatement := by
  constructor
  · intro p q
    constructor
    · intro r t x y A
      dsimp only
      let a := determinant A
      let c : ℂ := (|A.val.det| : ℝ)
      have hδ : (((normalizedAbsUnits ℝ a : ℝ≥0) : ℝ) : ℂ) = c := by
        rw [normalizedAbsUnits_apply, Module.finrank_self, pow_one, Real.norm_eq_abs]
        rfl
      have hχ : (↑((nnnormHom : ℝ →*₀ ℝ≥0) A.val.det ^ (t + 1 + (r + 1))) : ℂ) =
          c ^ (t + 1 + (r + 1)) := by
        simp only [NNReal.coe_pow, Complex.ofReal_pow, nnnormHom_apply, coe_nnnorm, Real.norm_eq_abs, c]
      rw [hχ, twistUnitCharacter_apply, twistUnitCharacter_apply, hδ, realWeight]
      exact cancelDeterminantWeight c _ _
        (Complex.ofReal_ne_zero.mpr (abs_ne_zero.mpr a.ne_zero)) (Units.ne_zero _) (Units.ne_zero _) _ _ _
    · intro r t h u
      let F (j : ℕ) := (Gammaℝ (segmentPairDeterminantExponent r t
        (u + (p.exponent - q.exponent)) + (j : ℂ) + 1 + ((p.mul q.inverse).parity.val : ℂ)))⁻¹
      change (∏ j : Fin (t + 1), F j.val) = _
      rw [Fin.prod_univ_eq_prod_range F, segmentPairRegularizer, min_eq_right h]
      apply Finset.prod_congr rfl
      intro j _
      simp only [F, segmentPairDeterminantExponent, realPairKernel, dualBlock, RealBlock.tensor,
        List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, RealBlock.lFactor,
        RealCharacterData.lFactor, realTateL, ReciprocalEntire.denominator_shift, gammaReal]
      congr 2
      simp only [RealCharacterData.mul, RealCharacterData.inverse]
      ring
  · intro p q
    constructor
    · intro r t x y A
      dsimp only
      let a := determinant A
      let c : ℂ := (‖A.val.det‖ ^ 2 : ℝ)
      have hδ : (((normalizedAbsUnits ℂ a : ℝ≥0) : ℝ) : ℂ) = c := by
        rw [normalizedAbsUnits_apply, Complex.finrank_real_complex]
        rfl
      have hχ : (↑(complexAbsHom A.val.det ^ (t + 1 + (r + 1))) : ℂ) =
          c ^ (t + 1 + (r + 1)) := by
        simp only [NNReal.coe_pow, Complex.ofReal_pow, coe_complexAbsHom, c]
      rw [hχ, twistUnitCharacter_apply, twistUnitCharacter_apply, hδ, complexWeight]
      exact cancelDeterminantWeight c _ _
        (Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr a.ne_zero)))
        (Units.ne_zero _) (Units.ne_zero _) _ _ _
    · intro r t h u
      let F (j : ℕ) := gammaNormalizer (p.mul q.inverse).weight
        (segmentPairDeterminantExponent r t (u + (p.exponent - q.exponent)) + (j : ℂ) + 1)
      change (∏ j : Fin (t + 1), F j.val) = _
      rw [Fin.prod_univ_eq_prod_range F, segmentPairRegularizer, min_eq_right h]
      apply Finset.prod_congr rfl
      intro j _
      simp only [F, segmentPairDeterminantExponent, gammaNormalizer, complexPairKernel,
        ComplexCharacterData.lFactor, complexTateL, ReciprocalEntire.denominator_shift, gammaComplex]
      congr 2
      simp only [ComplexCharacterData.mul, ComplexCharacterData.inverse]
      ring

end Langlands.NormalizedIntertwining.Archimedean
