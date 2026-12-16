import Langlands.Geometry.Perverse.TStructure

/-! # Ordinary bounds for the middle conditions and the zero-dimensional cut -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.Obj

namespace Langlands.Geometry.Perverse

attribute [local instance 30000] adicDerived

/-- Ordinary truncations stay constructible. The middle conditions are bounded by
ordinary ones with a gap at most the dimension. In dimension at most zero all
middle cuts exist. -/
def OrdinaryBoundsStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (X : Scheme.{u}) [TopologicalSpace.NoetherianSpace X],
    (∀ (K : Db ℓ X) (n : ℤ),
      ProEtale.boundedConstructible (coeff ℓ X) ((DerivedCategory.TStructure.t.truncLE n).obj K.obj) ∧
      ProEtale.boundedConstructible (coeff ℓ X) ((DerivedCategory.TStructure.t.truncGE n).obj K.obj) ∧
      (le ℓ X n K → K.obj.IsLE n) ∧ (K.obj.IsGE n → ge ℓ X n K) ∧
      ∀ d : ℕ, topologicalKrullDim X ≤ (d : ℕ∞) →
        (K.obj.IsLE (n - d) → le ℓ X n K) ∧ (ge ℓ X n K → K.obj.IsGE (n - d))) ∧
    (topologicalKrullDim X ≤ 0 → ∀ n : ℤ, HasMiddleCut ℓ X n)

end Langlands.Geometry.Perverse
