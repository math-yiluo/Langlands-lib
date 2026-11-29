import Langlands.Covering.BrylinskiDeligne.SymplecticSteinbergK2
import Langlands.GroupTheory.CentralCocycle
import Langlands.KTheory.MilnorK2

/-!
# Algebraic identities for Steinberg cocycles

Matsumoto, Proposition 5.7(a)–(d), printed pp. 28–29 (PDF pp. 29–30).
Source `matsumoto-1969-sous-groupes-arithmetiques`, SHA-256
`4ac51e1290e2ab3c633d5a55378eb078f88d824bb3d28aac3585fce0595db5ca`.
-/

namespace Langlands.Covering.BrylinskiDeligne

open Langlands.KTheory

universe u v

attribute [local instance] Langlands.trivialCoefficientAction

namespace SteinbergCocycle

/-- The normalized two-cocycle defining the central extension of the group of units. -/
def toCentralTwoCocycle {F : Type u} [Field F] {A : Type v} [CommGroup A]
    (c : SteinbergCocycle F A) : CentralTwoCocycle Fˣ A where
  toFun p := c p.1 p.2
  cocycle a b d := by
    change c (a * b) d * c a b = c b d * c a (b * d)
    simpa only [mul_comm] using c.cocycle a b d
  normalized := c.one_one

end SteinbergCocycle

/-- The identities and the commutativity criterion of Matsumoto's Proposition 5.7. -/
def SteinbergCocycleLawsStatement : Prop :=
  ∀ (F : Type u) [Field F] (A : Type v) [CommGroup A] (c : SteinbergCocycle F A),
    (∀ a b : Fˣ,
      c a b = c a (-(a * b)) ∧
      c a b = c (-(a * b)) b ∧
      c a b = c b⁻¹ a ∧
      c (a ^ 2) b = c a (b ^ 2)) ∧
    ∃ (s : SteinbergSymbol F A) (d : SteinbergCocycle F A),
      (∀ a b : Fˣ, s a b = c a (b ^ 2)) ∧
      (∀ a : Fˣ, s a (-1) = 1) ∧
      (∀ a b : Fˣ,
        d a b = (c b a)⁻¹ ∧ d a (b ^ 2) = s a b ∧ s a b = c a b * d a b) ∧
      (∀ t : SteinbergSymbol F A, (∀ a b : Fˣ, c a b = t a b) →
        ∀ a b : Fˣ, d a b = c a b ∧ s a b = (c a b) ^ 2) ∧
      ((∀ x y : c.toCentralTwoCocycle.Extension, x * y = y * x) ↔
        ∀ a b : Fˣ, s a b = 1)

end Langlands.Covering.BrylinskiDeligne
