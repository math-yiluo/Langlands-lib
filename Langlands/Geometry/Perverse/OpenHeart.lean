import Langlands.Geometry.Perverse.ImmersionSupport
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Adjunction.FullyFaithful

/-! # Restriction and its adjoints on the middle heart -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.Obj

namespace Langlands.Geometry.Perverse

attribute [local instance 30000] adicDerived

/-- An adjoint on each side, with invertible unit on the left and
invertible counit on the right. -/
def HasFullAdjoints {C D : Type*} [Category* C] [Category* D] (J : C ⥤ D) : Prop :=
  ∃ (L R : D ⥤ C) (a : L ⊣ J) (b : J ⊣ R), IsIso a.unit ∧ IsIso b.counit

/-- Pullback along `j` carries perverse objects to perverse objects. -/
def PreservesHeart (ℓ : ℕ) [Fact ℓ.Prime] {U X : Scheme.{u}} (j : U ⟶ X) : Prop :=
  ∀ K : Heart ℓ X, heart ℓ U ((pull ℓ j).obj K.obj)

/-- The restriction of derived pullback to the perverse hearts. -/
def restrictHeart (ℓ : ℕ) [Fact ℓ.Prime] {U X : Scheme.{u}} (j : U ⟶ X)
    (h : PreservesHeart ℓ j) : Heart ℓ X ⥤ Heart ℓ U :=
  (heart ℓ U).lift ((heart ℓ X).ι ⋙ pull ℓ j) h

/-- For an open immersion the two hearts are abelian and restriction
between them admits fully faithful left and right adjoints. -/
def OpenHeartStatement : Prop :=
  ∀ (F : Type u) [Field F], IsFiniteOrGeometric F →
  ∀ (ℓ : ℕ) [Fact ℓ.Prime], ringChar F ≠ ℓ →
  ∀ (X U : Scheme.{u}) (a : X ⟶ Spec (.of F)) [LocallyOfFiniteType a] [QuasiCompact a]
    (j : U ⟶ X) [IsOpenImmersion j],
    Nonempty (Abelian (Heart ℓ X)) ∧ Nonempty (Abelian (Heart ℓ U)) ∧
    ∃ h : PreservesHeart ℓ j, HasFullAdjoints (restrictHeart ℓ j h)

end Langlands.Geometry.Perverse
