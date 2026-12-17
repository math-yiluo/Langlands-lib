import Langlands.Geometry.Perverse.OpenIntermediate

/-! # Closed supports of intermediate extensions and simple perverse sheaves -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped CategoryTheory.Obj

namespace Langlands.Geometry.Perverse

attribute [local instance 30000] adicDerived

/-- The points with nonzero ordinary geometric cohomology in some degree. -/
def nonzeroLocus (ℓ : ℕ) [Fact ℓ.Prime] {X : Scheme.{u}} (K : Db ℓ X) : Set X :=
  {x | ∃ q : ℤ, ¬ IsZero ((stalk ℓ X x q).obj K)}

/-- The reduced closed support as a set of points of the ambient scheme. -/
def closedSupport (ℓ : ℕ) [Fact ℓ.Prime] {X : Scheme.{u}} (K : Db ℓ X) : Set X :=
  closure (nonzeroLocus ℓ K)

/-- An intermediate extension has support equal to the closure of its nonzero
locus on the open. A simple perverse sheaf has irreducible closed support. -/
def SimpleSupportStatement : Prop :=
  ∀ (F : Type u) [Field F], IsFiniteOrGeometric F →
  ∀ (ℓ : ℕ) [Fact ℓ.Prime], ringChar F ≠ ℓ →
  ∀ (X : Scheme.{u}) (a : X ⟶ Spec (.of F)) [LocallyOfFiniteType a] [QuasiCompact a]
    (K : Heart ℓ X),
    (∀ (U : Scheme.{u}) (j : U ⟶ X) [IsOpenImmersion j] (h : PreservesHeart ℓ j),
      NoBoundary (restrictHeart ℓ j h) K →
        closedSupport ℓ K.obj = closure (nonzeroLocus ℓ K.obj ∩ Set.range j.base)) ∧
    (Simple K → IsIrreducible (closedSupport ℓ K.obj))

end Langlands.Geometry.Perverse
