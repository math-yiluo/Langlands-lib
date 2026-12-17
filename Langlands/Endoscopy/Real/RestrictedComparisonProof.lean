import Langlands.Endoscopy.Real.RestrictedTrace

/-! # Restricted comparison for the chosen composite lift -/

set_option autoImplicit false

namespace Langlands.Endoscopy.Real.RestrictedTrace

universe k u

/-- On all isolating tests the global twisted character agrees with the pullback
of the unique continuous stable form with the prescribed product law. -/
theorem restrictedComparison : RestrictedComparisonStatement.{k,u} := by
  intro P D hm hv hs he hi
  refine ⟨hv.b P.chosen hm.member hm.square hm.composite, hs.product, hs.continuous, ?_, ?_⟩
  · intro B hB hprod
    apply hs.determines B D.stable hB hs.continuous
    intro l r
    exact (hprod l r).trans (hs.product l r).symm
  · have hdisc : D.stableDisc = (D.left.weight * D.right.weight) • D.stable := by
      apply hs.determines _ _ hs.discContinuous
      · exact continuous_const.mul hs.continuous
      · intro l r
        rw [he.product, hi.left hm.smallerLeft, hi.right hm.smallerRight,
          LinearMap.smul_apply, smul_eq_mul, hs.product, mul_mul_mul_comm]
    intro f hf
    have hother (H : {H : P.Datum // H ≠ P.group}) :
        (D.other H).coefficient * (D.other H).discrete ((D.other H).transfer.artin f) = 0 := by
      cases hshape : P.shape H.val with
      | product m n =>
        obtain ⟨hm', hn'⟩ := hm.productRanks H.val m n hshape
        rw [hi.vanishing H m n hshape hm' hn', LinearMap.zero_apply, mul_zero]
      | _ => rw [hf H (by simp [hshape, Shape.Simple]), map_zero, mul_zero]
    have hsum := he.stabilized f
    simp only [hother] at hsum
    have hisolated := sub_eq_zero.mp (hsum.unique hasSum_zero)
    apply mul_left_cancel₀ he.nonzero
    rw [← he.spectral, hisolated, hdisc, LinearMap.smul_apply, smul_eq_mul,
      ← mul_assoc, ← he.weights]

end Langlands.Endoscopy.Real.RestrictedTrace
