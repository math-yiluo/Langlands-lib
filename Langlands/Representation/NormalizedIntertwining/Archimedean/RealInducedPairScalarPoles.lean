import Langlands.Representation.Archimedean.RealInducedSwapIntegralNormalization

/-!
# Character factor poles in a real discrete-series crossing

In the closed right half-plane, a pole of a real character factor at one of
the four crossings forces a finite Fourier multiplier in a crossing to which
the discrete-series cancellation applies.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.Archimedean Langlands.LocalFactor.Archimedean
open RealCharacterInducedSwap RealCharacterPair
open RealInducedSwapIntegralNormalization RealInducedSwapRegularizedFamily
  RealInducedSwapRegularization

/-- The real Gamma factor for the exponent and parity difference of two characters has
a pole. -/
def RealCharacterFactorPole (x y : RealCharacterData) : Prop :=
  gammaReal.IsPole (x.exponent - y.exponent + (pairParity y x : ℂ))

/-- At least one of the four character factors in the real induced-block crossing
has a pole. The four pairs are those in `RealInducedSwapGeneric`. -/
def RealInducedPairCharacterPole (d e : ComplexCharacterData) : Prop :=
  RealCharacterFactorPole (chB d) (chA e) ∨
    RealCharacterFactorPole (chA d) (chA e) ∨
    RealCharacterFactorPole (chB d) (chB e) ∨
    RealCharacterFactorPole (chA d) (chB e)

private theorem isPole_add_nat {ν : ℂ} {a : ℕ} (h : gammaReal.IsPole (ν + (a : ℂ))) :
    ∃ r : ℕ, ν = -((a + 2 * r : ℕ) : ℂ) := by
  obtain ⟨r, hr⟩ := (gammaReal_isPole _).mp h
  refine ⟨r, ?_⟩
  push_cast
  linear_combination hr

private theorem exists_window_of_characterPole {d e : ComplexCharacterData}
    (hp : 0 < d.weight.natAbs) (hq : 0 < e.weight.natAbs)
    (hz : 0 ≤ (d.exponent - e.exponent).re) (h : RealInducedPairCharacterPole d e) :
    ∃ m : ℕ, (chB d).exponent - (chA e).exponent = -(m : ℂ) ∧
      (m % 2 = (e.weight.natAbs + 1) % 2 ∨
        min d.weight.natAbs e.weight.natAbs ≤ m ∧ m % 2 = e.weight.natAbs % 2) := by
  let ν := (chB d).exponent - (chA e).exponent
  have hac : (chA d).exponent - (chA e).exponent = ν + (d.weight.natAbs : ℂ) := by
    simp only [ν, chA_exponent, chB_exponent]
    ring
  have hbd : (chB d).exponent - (chB e).exponent = ν + (e.weight.natAbs : ℂ) := by
    simp only [ν, chA_exponent, chB_exponent]
    ring
  rcases h with hbc | hac' | hbd' | had
  · have hbc' : gammaReal.IsPole (ν + (((e.weight.natAbs + 1) % 2 : ℕ) : ℂ)) := by
      simpa only [RealCharacterFactorPole, parity_bc, Int.cast_natCast, ν] using hbc
    obtain ⟨r, hr⟩ := isPole_add_nat hbc'
    exact ⟨_, hr, Or.inl (by omega)⟩
  · have h : gammaReal.IsPole (ν +
        ((d.weight.natAbs + (d.weight.natAbs + e.weight.natAbs) % 2 : ℕ) : ℂ)) := by
      simpa only [RealCharacterFactorPole, hac, parity_ac, Int.cast_natCast, Nat.cast_add,
        add_assoc] using hac'
    obtain ⟨r, hr⟩ := isPole_add_nat h
    refine ⟨_, hr, Or.inr ⟨?_, ?_⟩⟩ <;> omega
  · have h : gammaReal.IsPole (ν + (e.weight.natAbs : ℂ)) := by
      simpa only [RealCharacterFactorPole, hbd, parity_bd, Int.cast_zero, add_zero] using hbd'
    obtain ⟨r, hr⟩ := isPole_add_nat h
    exact ⟨_, hr, Or.inr ⟨by omega, by omega⟩⟩
  · unfold RealCharacterFactorPole at had
    obtain ⟨r, hr⟩ := (gammaReal_isPole _).mp had
    have hnonpos : (-(2 * (r : ℂ))).re ≤ 0 := by
      have htwo : (2 : ℂ) * (r : ℂ) = ((2 * r : ℕ) : ℂ) := by
        push_cast
        rfl
      rw [htwo, Complex.neg_re, Complex.natCast_re]
      exact neg_nonpos.mpr (Nat.cast_nonneg _)
    have hre := (congrArg Complex.re hr).le.trans hnonpos
    simp only [chA_exponent, chB_exponent, Complex.sub_re, Complex.add_re,
      Complex.div_ofNat_re, Complex.natCast_re, parity_ad, Int.cast_natCast] at hre
    have hp' : (0 : ℝ) < d.weight.natAbs := by exact_mod_cast hp
    have hq' : (0 : ℝ) < e.weight.natAbs := by exact_mod_cast hq
    rw [Complex.sub_re] at hz
    exfalso
    linarith [Nat.cast_nonneg (α := ℝ) ((d.weight.natAbs + 1) % 2)]

private theorem small_window_cancels {d e : ComplexCharacterData} {m : ℕ}
    (hm : (chB d).exponent - (chA e).exponent = -(m : ℂ))
    (hsmall : m < min d.weight.natAbs e.weight.natAbs)
    (hpar : m % 2 = (e.weight.natAbs + 1) % 2) :
    Cancels d e (intervalChoices d.weight.natAbs e.weight.natAbs m) := by
  obtain ⟨_, hbd, _⟩ := exponent_differences hm
  unfold Cancels
  rw [hbd, parity_bd]
  right
  left
  exact ⟨((e.weight.natAbs : ℤ) - m).toNat, by omega,
    integerChoice_finite (by omega) (by omega) (by omega)⟩

private theorem small_window_totalOrder_le_one {p q m : ℕ} (hm : m < min p q) :
    totalOrder (intervalChoices p q m) ≤ 1 := by
  have hp : (0 : ℤ) < (p : ℤ) - m := by omega
  have hq : (0 : ℤ) < (q : ℤ) - m := by omega
  have hpq : (0 : ℤ) < (p : ℤ) + q - m := by omega
  simp only [totalOrder, intervalChoices,
    integerChoice_eq_none_of_positive (by omega : (↑((p + 1) % 2) : ℤ) = 0 ∨
      (↑((p + 1) % 2) : ℤ) = 1) hpq,
    integerChoice_eq_none_of_positive (by omega : (0 : ℤ) = 0 ∨ (0 : ℤ) = 1) hq,
    integerChoice_eq_none_of_positive (by omega : (↑((p + q) % 2) : ℤ) = 0 ∨
      (↑((p + q) % 2) : ℤ) = 1) hp, order, zero_add]
  split <;> omega

/-- A character factor pole on the closed half-plane gives valid choices with at most
one removed multiplier denominator and cancellation of the regularized numerator. -/
theorem exists_real_inducedPair_cancellation_of_characterPole {d e : ComplexCharacterData}
    (hp : 0 < d.weight.natAbs) (hq : 0 < e.weight.natAbs)
    (hz : 0 ≤ (d.exponent - e.exponent).re) (h : RealInducedPairCharacterPole d e) :
    ∃ c : Choices, Valid d e c ∧ totalOrder c ≤ 1 ∧ Cancels d e c := by
  obtain ⟨m, hm, hpar⟩ := exists_window_of_characterPole hp hq hz h
  have hre := congrArg Complex.re hm
  simp only [chA_exponent, chB_exponent, Complex.sub_re, Complex.add_re,
    Complex.div_ofNat_re, Complex.natCast_re, Complex.neg_re] at hre hz
  have htwice : 2 * m ≤ d.weight.natAbs + e.weight.natAbs := by
    have h : (2 : ℝ) * (m : ℝ) ≤ (d.weight.natAbs : ℝ) + (e.weight.natAbs : ℝ) := by
      linarith
    exact_mod_cast h
  refine ⟨intervalChoices d.weight.natAbs e.weight.natAbs m, intervalChoices_valid hm, ?_⟩
  by_cases hmin : min d.weight.natAbs e.weight.natAbs ≤ m
  · have hmax : m ≤ max d.weight.natAbs e.weight.natAbs := by omega
    constructor
    · rw [intervalChoices_totalOrder_indicator hp hq hmin hmax]
      split_ifs <;> omega
    · exact intervalChoices_cancels hp hq hmin hmax hm (by omega)
  · have hsmall := Nat.lt_of_not_ge hmin
    exact ⟨small_window_totalOrder_le_one hsmall,
      small_window_cancels hm hsmall (hpar.resolve_right fun h => hmin h.1)⟩

end Langlands.NormalizedIntertwining.Archimedean
