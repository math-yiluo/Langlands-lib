import Langlands.Endoscopy.TwistedGL.OrderedBlocks

/-! # Transport of the two GL block orders by the pinned twist -/

namespace Langlands.Endoscopy.TwistedGL

open GeneralLinear Geometric NormalizedIntertwining

/-- Reverse both the outer list and each inner list for the twisted parabolic. -/
def Strings.thetaRows {n : ℕ} {B : BlockShape n} (A : Strings B) : BlockRefinement B.reverse :=
  fun i => (A.rows i.rev).reverse

/-- The outer permutation acts on the first refinement. Transporting this action
through the two orders gives the twisted permutation of the standard module.
Both actions take a twisted exponent to the same exponent on the target. -/
def TwistedWeylStatement : Prop :=
  ∀ {n : ℕ} {B : BlockShape n} (A : Strings B) (σ : Equiv.Perm (Fin B.length)),
    A.Matches σ →
    let w := Strings.outer B σ
    let D := B.reverse.flatten A.thetaRows
    let τ := refinedPermutation B.reverse A.thetaRows σ
    D = A.first.reverse ∧ permutedShape D τ = A.first ∧
    w * thetaWeyl A.w₁ = A.w₁ * w ∧
    A.wPrime σ = A.w₂⁻¹ * A.w₁⁻¹ * w * thetaWeyl A.w₁ * thetaWeyl A.w₂ ∧
    ∃ ρ : Equiv.Perm (Fin A.first.length),
      let ρ' := A.secondOrder⁻¹ * ρ * thetaWeyl A.secondOrder
      HEq τ ρ ∧ permutedShape A.first.reverse ρ = A.first ∧
      w = A.first.reverse.blockPermutation ρ⁻¹ ∧
      (∀ i, (A.label (ρ i)).1 = σ (A.label i.rev).1.rev ∧
        A.exponent (ρ i) = -A.exponent i.rev) ∧
      ρ * thetaWeyl A.reversal = A.reversal * ρ ∧
      permutedShape A.second.reverse ρ' = A.second ∧
      A.wPrime σ = A.second.reverse.blockPermutation ρ'⁻¹ ∧
      (∀ i, A.exponent (A.secondOrder (ρ' i)) = -A.exponent (A.secondOrder i.rev)) ∧
      (∀ i j, i < j → ρ' j < ρ' i →
        A.exponent (A.secondOrder i.rev) = A.exponent (A.secondOrder j.rev))

end Langlands.Endoscopy.TwistedGL
