import Langlands.Stabilization.Local.Weighted.DescentCoefficients

/-! # Descent coefficients along a flag -/

open Classical

namespace Langlands.Stabilization.Local.Weighted

universe u v

/-- MW II.1.7(5), in the notation of II.2.11. `L` represents the split
component of `L₁`, `K` that of `L₂` and `P` that of `L′`. The stable formula
uses the product of fixed centers in the complementary case. -/
def DescentFlagLaws : Prop :=
  ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (G R M L K P : Submodule ℝ E), G ≤ L → L ≤ K → K ≤ R →
    G ≤ P → P ≤ M → P ≤ K → M ≤ R →
    descentD P R M K * descentD G K P L = (if M ⊓ K = P then descentD G R M L else 0) ∧
    ∀ (H : Type v) [CommGroup H] (ZG ZM ZL ZK ZP : Subgroup H),
      ZG ≤ ZP → ZP ≤ ZM → (descentD G K P L ≠ 0 → ZK = ZP ⊔ ZL) →
      descentE P R M K ZP ZM ZK * descentE G K P L ZG ZP ZL =
        (if M ⊓ K = P then descentE G R M L ZG ZM ZL else 0)

end Langlands.Stabilization.Local.Weighted

#check Langlands.Stabilization.Local.Weighted.DescentFlagLaws
