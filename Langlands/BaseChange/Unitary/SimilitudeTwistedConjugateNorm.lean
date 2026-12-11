import Langlands.BaseChange.Unitary.UnramifiedSimilitude

/-! # The norm of a twisted conjugate -/

noncomputable section

namespace Langlands.BaseChange.Unitary.UnramifiedSimilitudeDatum

variable {F : Type*} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {n : ℕ} (D : UnramifiedSimilitudeDatum F n)

variable [NeZero n]

theorem norm_twistedConj (y δ : D.upper.G) :
    D.norm (y⁻¹ * δ * D.action y) = y⁻¹ * D.norm δ * y := by
  change orderedNorm D.action D.degree (y⁻¹ * δ * D.action y) = _
  rw [orderedNorm_twistedConj, D.action_period, MulAut.one_apply]
  rfl

end Langlands.BaseChange.Unitary.UnramifiedSimilitudeDatum
