import Langlands.Geometry.Perverse.ClosedImage

/-! # Closed direct image on the middle perverse heart -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.Obj

namespace Langlands.Geometry.Perverse

attribute [local instance 30000] adicDerived

/-- Direct image restricted to the middle perverse hearts. -/
def pushHeart (ℓ : ℕ) [Fact ℓ.Prime] {X Z : Scheme.{u}} (i : Z ⟶ X)
    (r : PushStable ℓ i) (b : ClosedBounds ℓ i r) : Heart ℓ Z ⥤ Heart ℓ X :=
  (heart ℓ X).lift ((heart ℓ Z).ι ⋙ push ℓ i r) fun K ↦
    ⟨(b K.obj 0).1.mpr K.property.1, (b K.obj 0).2.mpr K.property.2⟩

/-- Closed direct image embeds the middle heart as the objects supported
on the closed subscheme and preserves and reflects simplicity. -/
def ClosedHeartStatement : Prop :=
  ∀ (F : Type u) [Field F], IsFiniteOrGeometric F →
  ∀ (ℓ : ℕ) [Fact ℓ.Prime], ringChar F ≠ ℓ →
  ∀ (X Z : Scheme.{u}) (a : X ⟶ Spec (.of F)) [LocallyOfFiniteType a] [QuasiCompact a]
    (i : Z ⟶ X) [IsClosedImmersion i],
    ∃ (r : PushStable ℓ i) (b : ClosedBounds ℓ i r),
      let I := pushHeart ℓ i r b
      I.Full ∧ I.Faithful ∧
      (∀ K : Heart ℓ X, closedSupport ℓ K.obj ⊆ Set.range i.base ↔
        ∃ L : Heart ℓ Z, Nonempty (I.obj L ≅ K)) ∧
      ∀ L : Heart ℓ Z, Simple (I.obj L) ↔ Simple L

end Langlands.Geometry.Perverse
