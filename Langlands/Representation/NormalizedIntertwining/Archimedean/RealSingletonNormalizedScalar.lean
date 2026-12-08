import Langlands.Representation.NormalizedIntertwining.Archimedean.RealInducedPairReducedIntegral
import Langlands.Representation.NormalizedIntertwining.Archimedean.NormalizingFactor
import Langlands.Global.RankinSelberg.RealRankZeroLocal

/-! # The scalar of a normalized real singleton exchange -/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.Archimedean Langlands.LocalFactor.Archimedean MeasureTheory
open Langlands.Global.RankinSelbergGlobal.ArchimedeanLocal (realSelfDualMeasure)
open Langlands.Global.RankinSelbergGlobal.RealRankZero (sgn realPairEpsilon_character)
open RealCharacterPair RealInducedSwapGeneric
open scoped NNReal

/-- The factor left by the lowest Fourier mode after the Gamma quotient
cancels against the normalization of a singleton exchange. -/
def realNormalizedCharacterSwapScalar (a : ℝˣ) (c d : RealCharacterData) (z : ℂ) : ℂ :=
  realCharacterSwapPhase (realSelfDualMeasure a) (pairParity d c) *
    (realParameterSystem.pairEpsilon [.character c] [.character d.inverse] a z : ℂ)

private theorem parity_mul_inverse (c d : RealCharacterData) :
    (c.mul d.inverse).parity.val = (pairParity d c).natAbs := by
  change (c.parity.val + d.parity.val) % 2 =
    (((d.parity.val + c.parity.val) % 2 : ℕ) : ℤ).natAbs
  rw [Int.natAbs_natCast, Nat.add_comm]

private theorem realSelfDualMeasure_haarScale (a : ℝˣ) :
    Measure.addHaarScalarFactor (realSelfDualMeasure a).measure (volume : Measure ℝ) =
      NNReal.sqrt ‖(a : ℝ)‖₊ := by
  simp [realSelfDualMeasure, realScaledMeasure_measure]

/-- The residual scalar is a power of the additive scale times the sign phase. -/
theorem realNormalizedCharacterSwapScalar_eq (a : ℝˣ) (c d : RealCharacterData) (z : ℂ) :
    realNormalizedCharacterSwapScalar a c d z =
      ((|(a : ℝ)| : ℝ) : ℂ) ^ (z + c.exponent - d.exponent) *
        (-sgn a) ^ (pairParity d c).natAbs := by
  let b : ℂ := ((|(a : ℝ)| : ℝ) : ℂ)
  let r : ℂ := (NNReal.sqrt ‖(a : ℝ)‖₊ : ℂ)
  let u := z + c.exponent - d.exponent
  let e := (pairParity d c).natAbs
  have hb : b ≠ 0 := Complex.ofReal_ne_zero.mpr (abs_ne_zero.mpr a.ne_zero)
  have hr : r ^ 2 = b := by
    change ((NNReal.sqrt ‖(a : ℝ)‖₊ : ℝ≥0) : ℂ) ^ 2 = ((|(a : ℝ)| : ℝ) : ℂ)
    rw [← Complex.ofReal_pow, ← NNReal.coe_pow, NNReal.sq_sqrt]
    rfl
  have harg : z + (c.mul d.inverse).exponent - 1 = u - 1 := by
    change z + (c.exponent + -d.exponent) - 1 = _
    ring
  have hpow : b ^ (u - 1) * b = b ^ u := by
    calc
      _ = b ^ (u - 1 + 1) := by rw [Complex.cpow_add _ _ hb, Complex.cpow_one]
      _ = _ := by rw [sub_add_cancel]
  unfold realNormalizedCharacterSwapScalar realCharacterSwapPhase
  rw [realSelfDualMeasure_haarScale]
  change (r * Complex.I ^ e) *
      (realPairEpsilon [.character c] [.character d.inverse] a (NNReal.sqrt ‖(a : ℝ)‖₊) _ z : ℂ) = _
  rw [realPairEpsilon_character, parity_mul_inverse, harg]
  change (r * Complex.I ^ e) * (r * sgn a ^ e * b ^ (u - 1) * Complex.I ^ e) =
    b ^ u * (-sgn a) ^ e
  calc
    _ = (b ^ (u - 1) * r ^ 2) * ((Complex.I * Complex.I) ^ e * sgn a ^ e) := by
      rw [mul_pow]
      ring
    _ = _ := by rw [hr, hpow, Complex.I_mul_I, ← mul_pow, neg_one_mul]

/-- The residual scalars for the two directions of a real singleton swap are reciprocal. -/
def RealNormalizedCharacterSwapScalarInverseStatement : Prop :=
  ∀ (a : ℝˣ) (c d : RealCharacterData) (z : ℂ),
    realNormalizedCharacterSwapScalar a d c (-z) * realNormalizedCharacterSwapScalar a c d z = 1

theorem realNormalizedCharacterSwapScalarInverse : RealNormalizedCharacterSwapScalarInverseStatement := by
  intro a c d z
  rw [realNormalizedCharacterSwapScalar_eq, realNormalizedCharacterSwapScalar_eq, pairParity_comm c d]
  let b : ℂ := ((|(a : ℝ)| : ℝ) : ℂ)
  let u := z + c.exponent - d.exponent
  let e := (pairParity d c).natAbs
  have hb : b ≠ 0 := Complex.ofReal_ne_zero.mpr (abs_ne_zero.mpr a.ne_zero)
  have he : (-sgn a) ^ e * (-sgn a) ^ e = 1 := by
    rw [← mul_pow, neg_mul_neg, ← pow_two,
      Langlands.LocalFactor.RealTate.sign_sq_eq_one a.ne_zero, one_pow]
  change b ^ (-z + d.exponent - c.exponent) * (-sgn a) ^ e * (b ^ u * (-sgn a) ^ e) = 1
  rw [show -z + d.exponent - c.exponent = -u by dsimp [u]; ring,
    mul_mul_mul_comm, he, mul_one, ← Complex.cpow_add _ _ hb, neg_add_cancel, Complex.cpow_zero]

end Langlands.NormalizedIntertwining.Archimedean
