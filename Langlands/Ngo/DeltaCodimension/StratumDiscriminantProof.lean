import Langlands.Ngo.DeltaCodimension.RootStratum

/-! # Order of the full discriminant on a root valuation stratum -/

set_option autoImplicit false

namespace Langlands.Ngo.DeltaCodimension

/-- The discriminant is nonzero on the stratum and its order in the ramified
parameter is the sum of the prescribed root orders. -/
theorem stratumDiscriminant : StratumDiscriminantStatement := by
  rintro k ι X Y _ _ _ _ _ _ P _ F w ζ m a ⟨y, hy, heval⟩
  have hroot (i : ι) : (toralArc y (toralLinear k (P.root i))).order = ↑(m i) := by
    rw [toralArc, toralLinear, SymmetricAlgebra.lift_ι_apply, PowerSeries.order_eq_nat]
    simp only [LinearMap.coe_mk, AddHom.coe_mk, PowerSeries.coeff_mk]
    exact ⟨(hy.2 i).2, (hy.2 i).1⟩
  have horder : (PowerSeries.expand (orderOf w) (orderOf_pos w).ne'
      (invariantArc F a (rootDiscriminant k P))).order = ↑(∑ i, m i) := by
    rw [heval, rootDiscriminant_val, map_prod, PowerSeries.order_prod, Nat.cast_sum]
    exact Finset.sum_congr rfl fun i _ => hroot i
  constructor
  · intro h
    rw [h, map_zero, PowerSeries.order_zero] at horder
    exact ENat.natCast_ne_top _ horder.symm
  · rw [PowerSeries.order_expand, nsmul_eq_mul] at horder
    simpa only [Local.discriminantOrder, ENat.toNat_mul, ENat.toNat_natCast] using
      congrArg ENat.toNat horder

end Langlands.Ngo.DeltaCodimension
