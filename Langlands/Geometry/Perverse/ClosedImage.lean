import Langlands.Geometry.Perverse.SimpleSupport
import Langlands.Geometry.Perverse.SeparatedDirectImage

/-! # The essential image of direct image along a closed immersion -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.Obj

namespace Langlands.Geometry.Perverse

attribute [local instance 30000] adicDerived

/-- Closed direct image preserves and reflects both middle bounds. -/
def ClosedBounds (ℓ : ℕ) [Fact ℓ.Prime] {X Z : Scheme.{u}} (i : Z ⟶ X)
    (r : PushStable ℓ i) : Prop :=
  ∀ (K : Db ℓ Z) (n : ℤ),
    (le ℓ X n ((push ℓ i r).obj K) ↔ le ℓ Z n K) ∧
    (ge ℓ X n ((push ℓ i r).obj K) ↔ ge ℓ Z n K)

/-- Direct image along a closed immersion is fully faithful, preserves and
reflects the middle bounds, and identifies complexes supported on the closed
subscheme by the adjunction unit. -/
def ClosedImageStatement : Prop :=
  ∀ (F : Type u) [Field F] (ℓ : ℕ) [Fact ℓ.Prime], ringChar F ≠ ℓ →
  ∀ (X Z : Scheme.{u}) (a : X ⟶ Spec (.of F)) [LocallyOfFiniteType a] [QuasiCompact a]
    (i : Z ⟶ X) [IsClosedImmersion i],
    ∃ r : PushStable ℓ i, IsIso (pullPush ℓ i r).counit ∧ ClosedBounds ℓ i r ∧
      ∀ K : Db ℓ X, closedSupport ℓ K ⊆ Set.range i.base ↔ IsIso ((pullPush ℓ i r).unit.app K)

end Langlands.Geometry.Perverse
