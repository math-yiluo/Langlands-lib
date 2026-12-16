import Langlands.Ngo.DiscriminantNormalization

/-! # Comparing the discriminant and common-volume normalizations -/

namespace Langlands.Ngo

open PowerSeries

/-- The order of the complementary divisor gives the exponent on the stable side
of both local comparisons. -/
theorem discriminantNormalization : DiscriminantNormalizationStatement := by
  intro k _ _ g h r hg hassoc q dG dH e ΔG ΔH
  rw [pow_two] at hassoc
  have hprod := hassoc.ne_zero_iff.mp hg
  have hh := left_ne_zero_of_mul hprod
  have hr := left_ne_zero_of_mul (right_ne_zero_of_mul hprod)
  have hord : dG = dH + 2 * e := by
    obtain ⟨u, hu⟩ := hassoc.symm
    apply ENat.natCast_inj.mp
    dsimp only [dG, dH, e]
    rw [two_mul, Nat.cast_add, Nat.cast_add, coe_toNat_order hg, coe_toNat_order hh,
      coe_toNat_order hr, ← hu, order_mul, order_zero_of_isUnit u.isUnit, add_zero,
      order_mul, order_mul]
  have hq : 0 < (q : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hs := (Real.sqrt_pos_of_pos hq).ne'
  have hΔG : ΔG ≠ 0 := inv_ne_zero (pow_ne_zero dG hs)
  have hratio : ΔH / ΔG = (q : ℝ) ^ e := by
    dsimp only [ΔH, ΔG, discriminantFactor]
    rw [hord, inv_div_inv, pow_add, pow_mul, Real.sq_sqrt hq.le,
      mul_div_cancel_left₀ _ (pow_ne_zero _ hs)]
  refine ⟨hh, hr, hord, hratio, ?_⟩
  intro Oκ SO
  have cancel (V : ℝ) (hV : V ≠ 0) :
      (V : ℂ) * Oκ = (q : ℂ) ^ e * ((V : ℂ) * SO) ↔ Oκ = (q : ℂ) ^ e * SO := by
    rw [mul_left_comm ((q : ℂ) ^ e) (V : ℂ), mul_right_inj' (Complex.ofReal_ne_zero.mpr hV)]
  refine ⟨?_, fun V hV => cancel V hV.ne'⟩
  rw [(div_eq_iff hΔG).mp hratio, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_natCast, mul_assoc]
  exact cancel ΔG hΔG

end Langlands.Ngo
