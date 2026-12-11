import Langlands.Representation.Shahidi.LeviJacquetPairStagePullback
import Langlands.Representation.RankinSelberg.SpectralRescaling
import Langlands.Representation.RankinSelberg.RationalEvaluation

/-! # Rational product from the coarse and adjacent Jacquet scalars -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shahidi

open RankinSelberg RankinSelberg.RationalEvaluation

private theorem value_eq_product_of_signed_pullbacks (w x y z : ℂ) (hw : w ≠ 0) (m n : ℕ)
    (h : (w ^ (m + n))⁻¹ * z * (((w ^ m)⁻¹ * x)⁻¹ * ((w ^ n)⁻¹ * y)⁻¹) = 1) :
    z = x * y ∧ z ≠ 0 := by
  have hz : z ≠ 0 := by
    intro hzero
    simp [hzero] at h
  rw [← mul_inv] at h
  have hden : ((w ^ m)⁻¹ * x) * ((w ^ n)⁻¹ * y) ≠ 0 := by
    intro hzero
    simp [hzero] at h
  have he : (w ^ (m + n))⁻¹ * z = 1 * (((w ^ m)⁻¹ * x) * ((w ^ n)⁻¹ * y)) :=
    (div_eq_iff hden).mp (by simpa only [div_eq_mul_inv] using h)
  rw [one_mul, pow_add, mul_inv] at he
  refine ⟨mul_left_cancel₀ (mul_ne_zero (inv_ne_zero (pow_ne_zero m hw))
    (inv_ne_zero (pow_ne_zero n hw))) ?_, hz⟩
  calc
    ((w ^ m)⁻¹ * (w ^ n)⁻¹) * z = ((w ^ m)⁻¹ * x) * ((w ^ n)⁻¹ * y) := he
    _ = ((w ^ m)⁻¹ * (w ^ n)⁻¹) * (x * y) := by ring

universe uF

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p)

local notation "q" => F.canonicalTopologicalData.residueCardinality
local notation "hq" => F.canonicalTopologicalData.residueCardinality_gt_one

/-- On a right half-line of first exponents, the signed coefficient for
the coarse exchange times the two adjacent Jacquet pullback scalars is
one. The other exponents remain fixed. -/
abbrev FirstPastPairCoefficientScalarIdentity (b c : ℕ) (ω : F.Carrierˣ →* ℂˣ)
    (CAB CAC CABC : RatFunc ℂ) (s₂ s₃ : ℂ) : Prop :=
  ∃ R : ℝ, ∀ s : ℝ, R < s →
    (leviJacquetPairPullbackScalar F (b + 1 + c) ω CABC s)⁻¹ *
      (leviJacquetPairPullbackScalar F b ω CAB ((s : ℂ) - s₂) *
        leviJacquetPairPullbackScalar F c ω CAC ((s : ℂ) - s₃)) = 1

set_option maxHeartbeats 450000 in
/-- The pointwise signed scalar equation implies the rational product
identity with the two spectral variables shifted by the fixed exponents. -/
theorem firstPastPairCoefficient_eq_product {b c : ℕ} {ω : F.Carrierˣ →* ℂˣ}
    {CAB CAC CABC : RatFunc ℂ} {s₂ s₃ : ℂ}
    (h : FirstPastPairCoefficientScalarIdentity F b c ω CAB CAC CABC s₂ s₃) :
    CABC = rationalRescale (spectralShiftUnit q hq (-s₂)) CAB *
      rationalRescale (spectralShiftUnit q hq (-s₃)) CAC := by
  obtain ⟨R, hR⟩ := h
  let B := rationalRescale (spectralShiftUnit q hq (-s₂)) CAB
  let C := rationalRescale (spectralShiftUnit q hq (-s₃)) CAC
  have he (s : ℝ) (hs : R < s) :
      let x := spectralPoint q (s : ℂ)
      RegularAt CABC x ∧ RegularAt (B * C) x ∧
        RatFunc.eval (RingHom.id ℂ) x CABC = RatFunc.eval (RingHom.id ℂ) x (B * C) := by
    let x := spectralPoint q (s : ℂ)
    have hscalar := hR s hs
    simp only [leviJacquetPairPullbackScalar, inv_inv, Nat.add_assoc (b + 1) c 1] at hscalar
    obtain ⟨heval, hABC⟩ := value_eq_product_of_signed_pullbacks _ _ _ _
      (Units.ne_zero (ω (-1))) (b + 1) (c + 1) hscalar
    have hprod := heval ▸ hABC
    have hdenB := RegularAt.of_eval_ne_zero (mul_ne_zero_iff.mp hprod).1
    have hdenC := RegularAt.of_eval_ne_zero (mul_ne_zero_iff.mp hprod).2
    have hshiftB : CAB.denom.eval ((spectralShiftUnit q hq (-s₂) : ℂ) * x) ≠ 0 := by
      simpa only [RegularAt, x, coe_spectralShiftUnit, ← spectralPoint_add hq,
        ← sub_eq_add_neg] using hdenB
    have hshiftC : CAC.denom.eval ((spectralShiftUnit q hq (-s₃) : ℂ) * x) ≠ 0 := by
      simpa only [RegularAt, x, coe_spectralShiftUnit, ← spectralPoint_add hq,
        ← sub_eq_add_neg] using hdenC
    have hB : RegularAt B x := rationalRescale_denom_ne_zero _ _ _ hshiftB
    have hC : RegularAt C x := rationalRescale_denom_ne_zero _ _ _ hshiftC
    refine ⟨RegularAt.of_eval_ne_zero hABC, hB.mul hC, ?_⟩
    rw [RationalEvaluation.eval_mul hB hC]
    have hvalB := rationalRescale_eval _ _ _ hshiftB
    have hvalC := rationalRescale_eval _ _ _ hshiftC
    simpa only [B, C, hvalB, hvalC, x, coe_spectralShiftUnit, ← spectralPoint_add hq,
      ← sub_eq_add_neg] using heval
  apply rationalFunction_eq_of_infinite_eval_eq CABC (B * C)
    ((fun s : ℝ => spectralPoint q (s : ℂ)) '' Set.Ioi R)
    (infinite_spectralPoints_on_right hq R)
  · rintro _ ⟨s, hs, rfl⟩
    exact (he s hs).1
  · rintro _ ⟨s, hs, rfl⟩
    exact (he s hs).2.1
  · rintro _ ⟨s, hs, rfl⟩
    exact (he s hs).2.2

end Langlands.Shahidi
