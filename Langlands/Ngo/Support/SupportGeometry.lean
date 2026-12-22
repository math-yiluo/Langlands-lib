import Langlands.Ngo.Support.StableSupportMeeting

/-! # Support dimension, codimension and the generic stalk -/

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Langlands.Geometry.Perverse Langlands.AlgebraicGeometry

namespace Langlands.Ngo.Support

/-- A simple support on an irreducible base has complementary dimension and
codimension. Every simple with that support has the generic local form and
nonzero stalk in the indicated ordinary degree at the generic point. -/
def SupportGeometryStatement : Prop :=
  ∀ (F : Type u) [Field F], IsFiniteOrGeometric F →
  ∀ (ℓ : ℕ) [Fact ℓ.Prime], ringChar F ≠ ℓ →
  ∀ (X : Scheme.{u}) (a : X ⟶ Spec (.of F)) [LocallyOfFiniteType a] [QuasiCompact a]
    [IrreducibleSpace X] (s : ℕ), topologicalKrullDim X = (s : ℕ∞) →
  ∀ (T : Heart ℓ X) [Simple T],
    let Z := closedSupport ℓ T.obj
    ∃ z : ℕ, topologicalKrullDim Z = (z : ℕ∞) ∧ schemeCodim Z + (z : ℕ∞) = (s : ℕ∞) ∧
      ∀ R : Heart ℓ X, Simple R → closedSupport ℓ R.obj = Z →
        GenericSupportForm ℓ R z ∧ ∀ x : X, IsGenericPoint x Z →
          ¬ IsZero ((stalk ℓ X x (-(z : ℤ))).obj R.obj)

end Langlands.Ngo.Support
