import Langlands.Endoscopy.TwistedGL.OrderedBlocks
import Langlands.Group.GL.SingletonBlocks
import Langlands.Representation.Shahidi.TwoBlocks

/-! # Ordered strings and the GL₄ diagram in AGIKMS Example 3.4.3 -/

namespace Langlands.Endoscopy.TwistedGL

open GeneralLinear

namespace Example343

/-- Outer Levi of type `(3,1)`. -/
abbrev shape : BlockShape 4 := Shahidi.twoBlocks 3 1 (by decide) (by decide)

/-- The strings from the trivial characters tensored with `S₃` and `S₁`. -/
def strings : Strings shape where
  count _ := 1
  degree i _ := shape.size i
  dimension _ _ := 1
  degree_pos i _ := shape.positive i
  dimension_pos _ _ := Nat.one_pos
  rank i := by simp

/-- The outer Weyl element, acting on the four coordinates. -/
noncomputable def w : Equiv.Perm (Fin 4) := Strings.outer shape Fin.revPerm

end Example343

open Example343

/-- Both orders, the six permutations and the parameters of the untwisted and
pinned-twisted columns. The lists of weights use doubled exponents. -/
def Example343Statement : Prop :=
  let A := strings
  A.Matches Fin.revPerm ∧ A.first = BlockShape.singletons 4 ∧
  A.second = BlockShape.singletons 4 ∧
  (∃ e : Fin 4 ≃o Fin A.first.length,
    (fun i => A.exponent (e i)) = ![2, 0, -2, 0] ∧
    (fun i => A.exponent (A.secondOrder (e i))) = ![2, 0, 0, -2] ∧
    (fun i => A.exponent (A.reversal (e i))) = ![-2, 0, 2, 0] ∧
    (fun i => -A.exponent (e i.rev)) = ![0, 2, 0, -2] ∧
    (fun i => -A.exponent (A.reversal (e i.rev))) = ![0, -2, 0, 2]) ∧
  A.w₁ = Equiv.swap 0 2 ∧ A.w₂ = Equiv.swap 2 3 ∧
  thetaWeyl A.w₁ = Equiv.swap 1 3 ∧ thetaWeyl A.w₂ = Equiv.swap 0 1 ∧
  (fun i => w i) = ![3, 0, 1, 2] ∧ A.wPrime Fin.revPerm = Equiv.swap 1 2 ∧
  w * thetaWeyl A.w₁ * thetaWeyl A.w₂ = A.w₁ * A.w₂ * A.wPrime Fin.revPerm

end Langlands.Endoscopy.TwistedGL
