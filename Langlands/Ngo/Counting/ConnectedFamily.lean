import Langlands.Ngo.Counting.GeometricCompact

/-! # Compact supports in a connected family of automorphisms -/

noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open AlgebraicGeometry

namespace Langlands.Ngo.Counting

universe u

/-- Inclusion of a copy of `X` into the constant family parametrized by `T`. -/
def familyInclusion {S : Scheme.{u}} {T : Over S} (X : Over S)
    (t : Over.mk (𝟙 S) ⟶ T) : X ⟶ T ⊗ X :=
  lift (toUnit X ≫ t) (𝟙 X)

/-- Two members of the same connected algebraic family of automorphisms
induce identical pullbacks on compact supports with constant coefficients. -/
def ConnectedFamilyStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (K : Type u) [Field K] [IsAlgClosed K]
    [Fact (ringChar K).Prime] [Fact (ringChar K ≠ ℓ)]
    (X T : Over (Spec (.of K))) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    [IsSeparated X.hom] [LocallyOfFiniteType T.hom] [QuasiCompact T.hom]
    [IsSeparated T.hom] [ConnectedSpace T.left]
    (h : T ⊗ X ≅ T ⊗ X), h.hom ≫ fst T X = fst T X →
    ∀ (s t : Over.mk (𝟙 (Spec (.of K))) ⟶ T) (f g : X ≅ X),
      familyInclusion X s ≫ h.hom = f.hom ≫ familyInclusion X s →
      familyInclusion X t ≫ h.hom = g.hom ≫ familyInclusion X t →
      ∀ i, compactMap ℓ i f.hom = compactMap ℓ i g.hom

end Langlands.Ngo.Counting
