import Langlands.Representation.NormalizedIntertwining.Archimedean.RealMixedPairEntireNumerator
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealInducedPairScalarInverse

/-! Opposite reciprocal Gamma quotients for the two mixed-size real swaps. -/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean.RealMixedPair

open Langlands.Archimedean Langlands.LocalFactor Langlands.LocalFactor.Archimedean
open RealCharacterInducedSwap RealCharacterPair
open RealInducedSwapGeneric (pairParity_comm)

set_option autoImplicit false

private theorem symmetricShiftOrder_of_im_ne {g : ℂ} (hg : g.im ≠ 0) (ε : ℤ) :
    realGammaSymmetricShiftOrder g ε = 0 := by
  have h (δ : ℤ) : realGammaZeroOrder (g + (δ : ℂ)) = 0 :=
    realGammaZeroOrder_of_im_ne (by simpa using hg)
  have hn (δ : ℤ) : realGammaZeroOrder (-g + (δ : ℂ)) = 0 :=
    realGammaZeroOrder_of_im_ne (by simpa using hg)
  simp only [realGammaSymmetricShiftOrder, add_assoc, ← Int.cast_one (R := ℂ),
    ← Int.cast_add, h, hn, Int.natCast_zero, add_zero, sub_zero]

private theorem twoGapOrder (c : RealCharacterData) (d : ComplexCharacterData)
    (hd : 0 < d.weight.natAbs) (hz : (d.exponent - c.exponent).re = 0) :
    realGammaSymmetricShiftOrder ((chA d).exponent - c.exponent) (pairParity c (chA d)) +
      realGammaSymmetricShiftOrder ((chB d).exponent - c.exponent) (pairParity c (chB d)) = 0 := by
  by_cases hi : (d.exponent - c.exponent).im = 0
  · have hδ : d.exponent - c.exponent = 0 := Complex.ext (by simpa using hz) (by simpa using hi)
    let p : ℤ := d.weight.natAbs
    have hp : 0 < p := by
      change (0 : ℤ) < (d.weight.natAbs : ℤ)
      exact_mod_cast hd
    have hA : (chA d).exponent - c.exponent = (p : ℂ) / 2 := by
      rw [chA_exponent, add_sub_right_comm, hδ, zero_add]
      simp only [p, Int.cast_natCast]
    have hB : (chB d).exponent - c.exponent = ((-p : ℤ) : ℂ) / 2 := by
      rw [chB_exponent, sub_right_comm, hδ, zero_sub]
      simp only [p, Int.cast_neg, Int.cast_natCast, neg_div]
    rw [hA, hB, realGammaSymmetricShiftOrder_half _ _ (pairParity_eq c (chA d)),
      realGammaSymmetricShiftOrder_half _ _ (pairParity_eq c (chB d))]
    by_cases hpe : p % 2 = 0
    · have hnpe : (-p) % 2 = 0 := by omega
      have hpar : pairParity c (chA d) + pairParity c (chB d) = 1 := by
        have hNat : d.weight.natAbs % 2 = 0 := by
          change (d.weight.natAbs : ℤ) % 2 = 0 at hpe
          exact_mod_cast hpe
        have hc := c.parity.isLt
        rw [pairParity_c_chA, pairParity_comm c (chB d), pairParity_chB_c]
        omega
      have hcomp := pairParity_eq c (chA d)
      rw [ite_eq_right (show ¬ p % 2 ≠ 0 from fun h => h hpe),
        ite_eq_right (show ¬ (-p) % 2 ≠ 0 from fun h => h hnpe),
        ite_eq_right (ne_of_gt hp), ite_eq_right (neg_ne_zero.mpr (ne_of_gt hp))]
      split_ifs <;> omega
    · have hnpe : (-p) % 2 ≠ 0 := by omega
      rw [ite_eq_left hpe, ite_eq_left hnpe, add_zero]
  · have hA : ((chA d).exponent - c.exponent).im = (d.exponent - c.exponent).im := by
      simp [chA_exponent, Complex.sub_im, Complex.add_im, Complex.div_ofNat_im]
    have hB : ((chB d).exponent - c.exponent).im = (d.exponent - c.exponent).im := by
      simp [chB_exponent, Complex.sub_im, Complex.div_ofNat_im]
    rw [symmetricShiftOrder_of_im_ne (hA ▸ hi), symmetricShiftOrder_of_im_ne (hB ▸ hi), add_zero]

private def gammaOrder (b : Bool) (c : RealCharacterData) (d : ComplexCharacterData) (k : ℂ) :
    ℕ :=
  realGammaZeroOrder (firstArgument b c d + k) + realGammaZeroOrder (secondArgument b c d + k)

private theorem gammaOrder_balance_true (c : RealCharacterData) (d : ComplexCharacterData)
    (hd : 0 < d.weight.natAbs) (hz : (d.exponent - c.exponent).re = 0) :
    gammaOrder true c d 1 + gammaOrder false c d 1 =
      gammaOrder true c d 0 + gammaOrder false c d 0 := by
  have hrev (x : RealCharacterData) :
      realCharacterGammaArgument c x = -(x.exponent - c.exponent) + (pairParity c x : ℂ) := by
    rw [realCharacterGammaArgument, pairParity_comm x c]
    ring
  have hfwd (x : RealCharacterData) :
      realCharacterGammaArgument x c = x.exponent - c.exponent + (pairParity c x : ℂ) := rfl
  have ha := twoGapOrder c d hd hz
  simp only [realGammaSymmetricShiftOrder, ← hrev, ← hfwd] at ha
  simp [gammaOrder, firstArgument, secondArgument]
  omega

private theorem gammaOrder_balance (b : Bool) (c : RealCharacterData) (d : ComplexCharacterData)
    (hd : 0 < d.weight.natAbs) (hz : (relativeExponent b c d).re = 0) :
    gammaOrder b c d 1 + gammaOrder (!b) c d 1 =
      gammaOrder b c d 0 + gammaOrder (!b) c d 0 := by
  cases b
  · have hz' : (d.exponent - c.exponent).re = 0 := by
      change (c.exponent - d.exponent).re = 0 at hz
      rw [← neg_sub, Complex.neg_re, hz, neg_zero]
    simpa [add_comm] using gammaOrder_balance_true c d hd hz'
  · exact gammaOrder_balance_true c d hd hz

private theorem reciprocalGamma_factor (b : Bool) (c : RealCharacterData)
    (d : ComplexCharacterData) (k : ℂ) :
    ∃ Q : ℂ → ℂ, AnalyticAt ℂ Q 0 ∧ Q 0 ≠ 0 ∧
      ∀ z, reciprocalGamma b c d (k + z) = z ^ gammaOrder b c d k * Q z := by
  obtain ⟨A, hA, hA₀, hAf⟩ := gammaReal_translate_factor (firstArgument b c d + k)
  obtain ⟨B, hB, hB₀, hBf⟩ := gammaReal_translate_factor (secondArgument b c d + k)
  refine ⟨fun z => A z * B z, hA.mul hB, mul_ne_zero hA₀ hB₀, fun z => ?_⟩
  rw [reciprocalGamma, ← add_assoc, ← add_assoc, hAf, hBf, gammaOrder, realGammaZeroOrder,
    realGammaZeroOrder, pow_add]
  ring

/-- Ratio of the reciprocal real Gamma products at the shifted and unshifted arguments
of the two crossings. -/
def shiftedGammaQuotient (b : Bool) (c : RealCharacterData) (d : ComplexCharacterData) (z : ℂ) :
    ℂ :=
  reciprocalGamma b c d (1 + z) / reciprocalGamma b c d z

/-- The two opposite quotients have a product with an analytic extension and nonzero
center value on the equal-real-part boundary. -/
theorem shiftedGammaQuotient_opposite_analytic (b : Bool) (c : RealCharacterData)
    (d : ComplexCharacterData) (hd : 0 < d.weight.natAbs)
    (hz : (relativeExponent b c d).re = 0) :
    ∃ U : ℂ → ℂ, AnalyticAt ℂ U 0 ∧ U 0 ≠ 0 ∧
      ∀ z ≠ 0, U z = shiftedGammaQuotient b c d z * shiftedGammaQuotient (!b) c d (-z) := by
  obtain ⟨A, hA, hA₀, hAf⟩ := reciprocalGamma_factor b c d 1
  obtain ⟨B, hB, hB₀, hBf⟩ := reciprocalGamma_factor (!b) c d 1
  obtain ⟨C, hC, hC₀, hCf⟩ := reciprocalGamma_factor b c d 0
  obtain ⟨D, hD, hD₀, hDf⟩ := reciprocalGamma_factor (!b) c d 0
  let P (z : ℂ) := A z * B (-z) * (-1) ^ gammaOrder (!b) c d 1
  let Q (z : ℂ) := C z * D (-z) * (-1) ^ gammaOrder (!b) c d 0
  have haneg {G : ℂ → ℂ} (hG : AnalyticAt ℂ G 0) : AnalyticAt ℂ (fun z => G (-z)) 0 :=
    (show AnalyticAt ℂ G (-0) from by simpa using hG).comp analyticAt_id.neg
  have hP : AnalyticAt ℂ P 0 := (hA.mul (haneg hB)).mul analyticAt_const
  have hQ : AnalyticAt ℂ Q 0 := (hC.mul (haneg hD)).mul analyticAt_const
  have hP₀ : P 0 ≠ 0 := by simp [P, hA₀, hB₀]
  have hQ₀ : Q 0 ≠ 0 := by simp [Q, hC₀, hD₀]
  refine ⟨fun z => P z / Q z, hP.div hQ hQ₀, div_ne_zero hP₀ hQ₀, fun z hz₀ => ?_⟩
  have hf (k : ℂ) (X Y : ℂ → ℂ)
      (hX : ∀ t, reciprocalGamma b c d (k + t) = t ^ gammaOrder b c d k * X t)
      (hY : ∀ t, reciprocalGamma (!b) c d (k + t) = t ^ gammaOrder (!b) c d k * Y t) :
      reciprocalGamma b c d (k + z) * reciprocalGamma (!b) c d (k + -z) =
        z ^ (gammaOrder b c d k + gammaOrder (!b) c d k) *
          (X z * Y (-z) * (-1) ^ gammaOrder (!b) c d k) := by
    rw [hX, hY, ← mul_neg_one z, mul_pow, pow_add, mul_neg_one]
    ring
  have hnum := hf 1 A B hAf hBf
  have hden := hf 0 C D hCf hDf
  simp only [zero_add] at hden
  rw [shiftedGammaQuotient, shiftedGammaQuotient, div_mul_div_comm, hnum,
    hden, gammaOrder_balance b c d hd hz,
    mul_div_mul_left _ _ (pow_ne_zero _ hz₀)]

end Langlands.NormalizedIntertwining.Archimedean.RealMixedPair
