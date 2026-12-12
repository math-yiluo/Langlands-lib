import Langlands.Algebra.EventuallyZeroWittOperators
import Mathlib.RingTheory.WittVector.Isocrystal

/-! # Witt covectors of a perfect field and the fraction field modulo integral vectors -/

noncomputable section

set_option autoImplicit false

universe u

namespace Langlands.WittCovector

/-- The coefficient comparison normalized by the twisted scalar at every finite stage. -/
def PerfectFieldCovectorStatement (p : ℕ) [Fact p.Prime] (k : Type u) [Field k]
    [CharP k p] [PerfectRing k p] : Prop :=
  let W := WittVector p k
  let L := FractionRing W
  let q := (LinearMap.range (Algebra.linearMap W L)).mkQ
  let σ := WittVector.FractionRing.frobenius p k
  ∃ e : EventuallyZero p k k ≃ₗ[W] (L ⧸ LinearMap.range (Algebra.linearMap W L)),
    (∀ (n : ℕ) (x : W), e (ofStage p k k n (stageScalar p k k n x)) =
      q (algebraMap W L x / (p : L) ^ (n + 1))) ∧
    ∀ (z : EventuallyZero p k k) (y : L), e z = q y →
      e (frobenius p k k z) = q (σ y) ∧
      e (verschiebung p k k z) = q ((p : L) * σ.symm y)

end Langlands.WittCovector

end
