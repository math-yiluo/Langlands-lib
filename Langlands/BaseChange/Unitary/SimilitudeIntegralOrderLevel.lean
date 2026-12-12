import Langlands.BaseChange.Unitary.SimilitudeIntegralOrder

/-! # Integral similitudes and the matrix-unit level -/

set_option autoImplicit false

namespace Langlands.BaseChange.Unitary

universe r u v

/-- The hyperspecial level is the image of the similitudes of the matrix order over the
subring of integral multipliers. -/
def SimilitudeIntegralOrderLevel
    {S : Type r} [CommRing S] [TopologicalSpace S] [IsTopologicalRing S] [T2Space S]
    {n : ℕ} [NeZero n] (C : SimilitudeModel.{u, v} S n) (O : Subring S)
    (hO : ∀ s : S, HasCompactPowers s ↔ s ∈ O) : Prop :=
  (C.integralInclusion O hO).range = C.K.subgroup

end Langlands.BaseChange.Unitary
