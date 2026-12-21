import Langlands.Stabilization.Local.Weighted.DescentCoefficients

/-! # Support and normalization of the ordinary descent factors -/

open Langlands.Stabilization.Local.Weighted

set_option autoImplicit false

universe u v

namespace Langlands.Stabilization.Ordinary.Local

/-- For nested split components the two complementary-space tests agree.
Arthur's stable coefficient uses division by the relative index on all pairs.
For a proper inducing Levi the ambient term is absent in both formulas. -/
def OrdinaryDescentFactorsStatement : Prop :=
  ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (aG aR aM aL : Submodule ℝ E), aG ≤ aM → aM ≤ aR → aG ≤ aL → aL ≤ aR →
    (descentD aG aR aM aL ≠ 0 ↔ DescentComplementary aG aR aM aL) ∧
    (∀ (H : Type v) [Group H] (ZG ZM ZL : Subgroup H),
      descentE aG aR aM aL ZG ZM ZL = descentD aG aR aM aL / (ZG.relIndex (ZM ⊓ ZL) : ℝ)) ∧
    (aM < aR → aL = aG → descentD aG aR aM aL = 0 ∧
      ∀ (H : Type v) [Group H] (ZG ZM ZL : Subgroup H), descentE aG aR aM aL ZG ZM ZL = 0)

end Langlands.Stabilization.Ordinary.Local
