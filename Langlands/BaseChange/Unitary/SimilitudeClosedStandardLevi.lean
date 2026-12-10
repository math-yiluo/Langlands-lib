import Langlands.BaseChange.Unitary.SimilitudeSatake

/-! # Closedness of the standard Levi in a unitary similitude group -/

namespace Langlands.BaseChange.Unitary.SimilitudeModel

variable {S : Type*} [CommRing S] [TopologicalSpace S] {n : ℕ} (C : SimilitudeModel S n)

/-- The block-diagonal Levi is closed in the similitude group. -/
theorem isClosed_standardLevi (P : StandardLeviShape C.unitary) :
    IsClosed (C.standardLevi P : Set C.G) :=
  (isClosed_set_pi fun w _ => (P.blocks w).isClosed_leviSubgroup (C.unitary.B w)).preimage
    (ContinuousMulEquiv.piUnits.continuous.comp C.continuous_matrixUnit)

end Langlands.BaseChange.Unitary.SimilitudeModel
