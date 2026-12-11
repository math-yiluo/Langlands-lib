import Langlands.BaseChange.Unitary.UnramifiedSimilitude

/-! # The base factors of an unramified similitude datum -/

noncomputable section

namespace Langlands.BaseChange.Unitary.UnramifiedSimilitudeDatum

variable {F : Type*} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {n : ℕ} (D : UnramifiedSimilitudeDatum F n)

/-- Every base factor lies under some factor of the scalar extension. -/
theorem componentSource_surjective : Function.Surjective D.componentSource := by
  classical
  intro v
  by_contra hv
  push Not at hv
  let x : D.base.M := Pi.single v 1
  have hx : D.coefficientExtend x = D.coefficientExtend 0 := by
    funext w
    rw [D.coefficientExtend_apply, map_zero, Pi.zero_apply]
    change D.componentExtend w (Pi.single v (1 : D.base.unitary.B v) (D.componentSource w)) = 0
    rw [Pi.single_eq_of_ne (hv w), map_zero]
  have h0 := congrFun (D.coefficientExtend_closed.injective hx) v
  change Pi.single v (1 : D.base.unitary.B v) v = 0 at h0
  rw [Pi.single_eq_same] at h0
  exact one_ne_zero h0

end Langlands.BaseChange.Unitary.UnramifiedSimilitudeDatum
