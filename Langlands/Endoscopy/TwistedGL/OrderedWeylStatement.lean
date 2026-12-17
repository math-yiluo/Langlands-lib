import Langlands.Endoscopy.TwistedGL.OrderedBlocks

/-! # The two standard orders and Weyl elements for the GL quotient -/

namespace Langlands.Endoscopy.TwistedGL

open GeneralLinear Geometric NormalizedIntertwining

/-- Orders of the weight spaces, the opposite weights in each outer block,
and the two permutations used to reach the quotient in AGIKMS §3.3. -/
def OrderedWeylStatement : Prop :=
  ∀ {n : ℕ} {B : BlockShape n} (A : Strings B),
    (∀ i a, A.width i (-a) = A.width i a) ∧
    (∀ i j : Fin A.first.length,
      i < j ↔ (A.label i).1 < (A.label j).1 ∨
        ((A.label i).1 = (A.label j).1 ∧ A.exponent i > A.exponent j)) ∧
    (∀ i j : Fin A.second.length,
      i < j ↔ A.exponent (A.secondOrder i) > A.exponent (A.secondOrder j) ∨
        (A.exponent (A.secondOrder i) = A.exponent (A.secondOrder j) ∧
          (A.label (A.secondOrder i)).1 < (A.label (A.secondOrder j)).1)) ∧
    (∀ i, A.exponent (A.reversal i) = -A.exponent i ∧
      A.first.size (A.reversal i) = A.first.size i) ∧
    (∀ i j, i < j → (A.reversal j < A.reversal i ↔ (A.label i).1 = (A.label j).1)) ∧
    A.w₁ ∈ blockWeyl B ∧ permutedShape A.first A.reversal = A.first ∧
    A.w₂ = A.second.blockPermutation A.secondOrder⁻¹ ∧
    permutedShape A.second A.secondOrder = A.first ∧
    (∀ i j, i < j → A.secondOrder j < A.secondOrder i →
      A.exponent (A.secondOrder i) > A.exponent (A.secondOrder j))

end Langlands.Endoscopy.TwistedGL
