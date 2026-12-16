import Langlands.Geometry.Perverse.TStructure
import Langlands.Geometry.Perverse.ImmersionSupport

/-! # Gluing one middle truncation triangle across a closed complement -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Pretriangulated
open scoped CategoryTheory.Obj

namespace Langlands.Geometry.Perverse

attribute [local instance 30000] adicDerived

/-- The middle truncation problem for a single bounded constructible complex. -/
def HasMiddleCutFor (ℓ : ℕ) [Fact ℓ.Prime] {X : Scheme.{u}} (K : Db ℓ X) (n : ℤ) : Prop :=
  ∃ A B : Db ℓ X, le ℓ X n A ∧ ge ℓ X (n + 1) B ∧
    ∃ (f : A.obj ⟶ K.obj) (g : K.obj ⟶ B.obj) (h : B.obj ⟶ A.obj⟦(1 : ℤ)⟧),
      Triangle.mk f g h ∈ distTriang _

/-- A cut on the open restriction of one complex extends if cuts at the same
index exist on the closed complement. -/
def OpenClosedCutStatement : Prop :=
  ∀ (k : Type u) [Field k] (ℓ : ℕ) [Fact ℓ.Prime], ringChar k ≠ ℓ →
  ∀ (X : Scheme.{u}) (a : X ⟶ Spec (.of k)) [LocallyOfFiniteType a] [QuasiCompact a]
    (U Z : Scheme.{u}) (j : U ⟶ X) [IsOpenImmersion j] (i : Z ⟶ X) [IsClosedImmersion i],
    IsCompl (Set.range j.base) (Set.range i.base) →
    ∀ (K : Db ℓ X) (n : ℤ), HasMiddleCutFor ℓ ((pull ℓ j).obj K) n →
      HasMiddleCut ℓ Z n → HasMiddleCutFor ℓ K n

end Langlands.Geometry.Perverse
