import Langlands.Stabilization.Local.Weighted.DescentCoefficients

/-! # Complementary split components and the two descent coefficients -/

namespace Langlands.Stabilization.Local.Weighted

universe u v

/-- The linear geometry underlying the passage from (3) to (4) in MW II.1.14.
`P` stands for an ambient endoscopic split component containing `G`. -/
def DescentGeometryLaws : Prop :=
  ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (G R M L : Submodule ℝ E), G ≤ M → M ≤ R → G ≤ L → L ≤ R →
    (descentD G R M L ≠ 0 ↔ M ⊓ L = G ∧ M ⊔ L = R) ∧
    (DescentComplementary G R M L ↔ descentD G R M L ≠ 0) ∧
    (∀ P, G ≤ P → P ≤ M → P ≤ L → descentD G R M L ≠ 0 → P = G) ∧
    ∀ (H : Type v) [Group H] (ZG ZM ZL : Subgroup H),
      descentE G R M L ZG ZM ZL = descentD G R M L / (ZG.relIndex (ZM ⊓ ZL) : ℝ)

end Langlands.Stabilization.Local.Weighted

#check Langlands.Stabilization.Local.Weighted.DescentGeometryLaws
