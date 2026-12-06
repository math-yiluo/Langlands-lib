import Langlands.Representation.Whittaker.Spherical
import Langlands.Representation.Conductor.OrderedUnramifiedProductComparison
import Langlands.Representation.RankinSelberg.SpectralRescaling

/-! # The shifted Borel coefficient on a two-block torus -/

noncomputable section

namespace Langlands.Shahidi

open GeneralLinear.Spherical (halfModulus)
open Conductor.OrderedUnramifiedProductComparison (prod_zpow_eq_zpow_sum)
open RankinSelberg (spectralPoint spectralShiftUnit coe_spectralShiftUnit)

variable {r t q : ℕ}

/-- The order exponent of the two-block parabolic modulus on uniformizer powers.
The normalized determinant norms of the two blocks are `q ^ (-∑ lam)` and `q ^ (-∑ eta)`. -/
def twoBlockTorusModulusExponent (lam : Fin (r + 1) → ℤ) (eta : Fin (t + 1) → ℤ) : ℤ :=
  -((t + 1 : ℕ) : ℤ) * (∑ i, lam i) + ((r + 1 : ℕ) : ℤ) * (∑ j, eta j)

private def borelHalfExponent {n : ℕ} (lam : Fin (n + 1) → ℤ) : ℤ :=
  -∑ i : Fin (n + 1), ((n : ℤ) - 2 * (i : ℤ)) * lam i

private theorem borelHalfExponent_append (lam : Fin (r + 1) → ℤ) (eta : Fin (t + 1) → ℤ) :
    borelHalfExponent (n := r + 1 + t) (Fin.addCases (m := r + 1) (n := t + 1) lam eta) =
      borelHalfExponent lam + borelHalfExponent eta + twoBlockTorusModulusExponent lam eta := by
  have hleft (i : Fin (r + 1)) :
      ((r + 1 + t : ℕ) : ℤ) - 2 * ((Fin.castAdd (t + 1) i).val : ℤ) =
        ((r : ℤ) - 2 * (i : ℤ)) + (t + 1 : ℕ) := by
    simp only [Fin.val_castAdd, Nat.cast_add, Nat.cast_one]
    ring
  have hright (j : Fin (t + 1)) :
      ((r + 1 + t : ℕ) : ℤ) - 2 * ((Fin.natAdd (r + 1) j).val : ℤ) =
        ((t : ℤ) - 2 * (j : ℤ)) - (r + 1 : ℕ) := by
    simp only [Fin.val_natAdd, Nat.cast_add, Nat.cast_one]
    ring
  unfold borelHalfExponent twoBlockTorusModulusExponent
  let w (i : Fin ((r + 1) + (t + 1))) : ℤ :=
    (((r + 1 + t : ℕ) : ℤ) - 2 * (i : ℤ)) * Fin.addCases lam eta i
  change -(∑ i, w i) = _
  rw [Fin.sum_univ_add w]
  dsimp only [w]
  simp only [Fin.addCases_left, Fin.addCases_right, hleft, hright, add_mul, sub_mul,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

private theorem halfModulus_append (hq : 1 < q) (lam : Fin (r + 1) → ℤ) (eta : Fin (t + 1) → ℤ) :
    halfModulus q (n := r + 1 + t) (Fin.addCases (m := r + 1) (n := t + 1) lam eta) =
      halfModulus q lam * halfModulus q eta *
        ((Real.sqrt q : ℝ) : ℂ) ^ twoBlockTorusModulusExponent lam eta := by
  have hqpos : (0 : ℝ) < q := by exact_mod_cast zero_lt_one.trans hq
  have hne : ((Real.sqrt q : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hqpos).ne'
  change ((Real.sqrt q : ℝ) : ℂ) ^
    borelHalfExponent (n := r + 1 + t) (Fin.addCases (m := r + 1) (n := t + 1) lam eta) = _
  rw [borelHalfExponent_append, zpow_add₀ hne, zpow_add₀ hne]
  rfl

private theorem crossPower_mul_shift (hq : 1 < q) (s : ℂ)
    (lam : Fin (r + 1) → ℤ) (eta : Fin (t + 1) → ℤ) (hbalance : (∑ i, lam i) + (∑ j, eta j) = 0) :
    ((Real.sqrt q : ℝ) : ℂ) ^ twoBlockTorusModulusExponent lam eta *
      spectralPoint q s ^ (∑ i, lam i) =
        (((q : ℝ) ^ twoBlockTorusModulusExponent lam eta : ℝ) : ℂ) ^
          ((1 : ℂ) / 2 + s / ((r + t + 2 : ℕ) : ℂ)) := by
  let N := r + t + 2
  let d := twoBlockTorusModulusExponent lam eta
  let L : ℤ := ∑ i, lam i
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by dsimp only [N]; omega)
  have hn : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (zero_lt_one.trans hq).ne'
  have hd : (d : ℂ) = -(N : ℂ) * (L : ℂ) := by
    have hb : (∑ j, eta j) = -L := eq_neg_of_add_eq_zero_right hbalance
    have h : d = -(N : ℤ) * L := by
      dsimp only [d, twoBlockTorusModulusExponent, N]
      rw [hb]
      push_cast
      change -((t : ℤ) + 1) * L + ((r : ℤ) + 1) * -L = -((r : ℤ) + t + 2) * L
      ring
    exact_mod_cast h
  have hexp : (d : ℂ) * ((1 : ℂ) / 2 + s / (N : ℂ)) =
      (d : ℂ) * ((1 : ℂ) / 2) + (L : ℂ) * (-s) := by
    rw [hd]
    field_simp
    ring
  have hsqrt : ((Real.sqrt q : ℝ) : ℂ) = (q : ℂ) ^ ((1 : ℂ) / 2) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (Nat.cast_nonneg q)]
    push_cast
    rfl
  change ((Real.sqrt q : ℝ) : ℂ) ^ d * spectralPoint q s ^ L = _
  rw [hsqrt, spectralPoint, ← Complex.cpow_int_mul, ← Complex.cpow_int_mul,
    ← Complex.cpow_add _ _ hn, ← hexp]
  simpa only [Real.rpow_intCast, Complex.ofReal_natCast, Complex.ofReal_intCast] using
    Complex.cpow_mul_ofReal_nonneg (Nat.cast_nonneg q : (0 : ℝ) ≤ q) (d : ℝ)
      ((1 : ℂ) / 2 + s / (N : ℂ))

private theorem shiftedTuple_append_prod (hq : 1 < q) (s : ℂ)
    (α : Fin (r + 1) → ℂˣ) (γ : Fin (t + 1) → ℂˣ)
    (lam : Fin (r + 1) → ℤ) (eta : Fin (t + 1) → ℤ) :
    (∏ i, ((Fin.addCases (fun j => α j * spectralShiftUnit q hq s) γ i : ℂˣ) : ℂ) ^
      (Fin.addCases lam eta i : ℤ)) =
      (∏ i, (α i : ℂ) ^ lam i) * spectralPoint q s ^ (∑ i, lam i) * ∏ j, (γ j : ℂ) ^ eta j := by
  have hu := congrArg (fun z : ℂˣ => (z : ℂ))
    (prod_zpow_eq_zpow_sum (spectralShiftUnit q hq s) Finset.univ lam)
  simp only [Units.coe_prod, Units.val_zpow_eq_zpow_val, coe_spectralShiftUnit] at hu
  rw [Fin.prod_univ_add (a := r + 1) (b := t + 1)]
  simp only [Fin.addCases_left, Fin.addCases_right, Units.val_mul, mul_zpow, Finset.prod_mul_distrib, hu,
    coe_spectralShiftUnit]

/-- With total torus order zero, shifting the first tuple by `q⁻ˢ` introduces the
factor `δ_P^(1/2+s/(r+t+2))` in the product of the two spherical values. -/
theorem shiftedBorelTorusCoefficient (hq : 1 < q) (s : ℂ)
    (α : Fin (r + 1) → ℂˣ) (γ : Fin (t + 1) → ℂˣ)
    (lam : Fin (r + 1) → ℤ) (eta : Fin (t + 1) → ℤ) (hbalance : (∑ i, lam i) + (∑ j, eta j) = 0) :
    halfModulus q (n := r + 1 + t) (Fin.addCases (m := r + 1) (n := t + 1) lam eta) *
      (∏ i, ((Fin.addCases (fun j => α j * spectralShiftUnit q hq s) γ i : ℂˣ) : ℂ) ^
        (Fin.addCases lam eta i : ℤ)) =
    (((q : ℝ) ^ twoBlockTorusModulusExponent lam eta : ℝ) : ℂ) ^
        ((1 : ℂ) / 2 + s / ((r + t + 2 : ℕ) : ℂ)) *
      (halfModulus q lam * ∏ i, (α i : ℂ) ^ lam i) *
      (halfModulus q eta * ∏ j, (γ j : ℂ) ^ eta j) := by
  rw [halfModulus_append hq, shiftedTuple_append_prod hq]
  rw [← crossPower_mul_shift hq s lam eta hbalance]
  ring

end Langlands.Shahidi
