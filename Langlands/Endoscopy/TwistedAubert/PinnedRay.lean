import Langlands.Endoscopy.TwistedAubert.GLChain
import Langlands.Group.GL.PrincipalLevelDominance

/-! # The pinned central ray at a reflection-stable cut -/

namespace Langlands.Endoscopy.TwistedAubert
open GeneralLinear
universe u

/-- A reflection-stable cut admits a pinned block scalar with strictly
ordered valuations. The twist preserves the opposite radical and every
principal level in the same coordinates. -/
def PinnedRayStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] {n : ℕ} (s : Cuts n), reflect s = s →
    let B := Aubert.ActualCutComplex.shape s
    let v := ValuativeRel.valuation F
    (∀ g, Shimura.KottwitzDual.twist n F g ∈ B.oppositeUnipotentSubgroup F ↔ g ∈ B.oppositeUnipotentSubgroup F) ∧
    (∀ j g, Shimura.KottwitzDual.twist n F g ∈ rankPrincipalLevel F n j ↔ g ∈ rankPrincipalLevel F n j) ∧
    ∀ π : Fˣ, v (π : F) < 1 →
      let c : Fin B.length → Fˣ := fun i => π ^ ((B.length : ℤ) - 1 - 2 * i.val)
      Shimura.KottwitzDual.twist n F (B.blockScalar F c) = B.blockScalar F c ∧
      ∀ i j, i < j → v (c i : F) < v (c j : F)

end Langlands.Endoscopy.TwistedAubert
