import Langlands.Geometry.Perverse.ImmersionSupport
import Mathlib.AlgebraicGeometry.Morphisms.Integral

/-! # Pullback of the middle support bound under integral morphisms -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped CategoryTheory.Obj

namespace Langlands.Geometry.Perverse

attribute [local instance 30000] adicDerived

/-- Geometric stalk vanishing pulls back pointwise. Integral maps preserve the
dimension of each point closure and the middle upper bound, and surjective
integral maps detect this bound. -/
def IntegralSupportStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (X Y : Scheme.{u}) (p : Y ⟶ X) (K : Db ℓ X),
    (∀ (y : Y) (q : ℤ), IsZero ((stalk ℓ X (p y) q).obj K) ↔
      IsZero ((stalk ℓ Y y q).obj ((pull ℓ p).obj K))) ∧
    ∀ [IsIntegralHom p],
      (∀ y : Y, topologicalKrullDim (closure ({y} : Set Y)) =
        topologicalKrullDim (closure ({p y} : Set X))) ∧
      (∀ n : ℤ, le ℓ X n K → le ℓ Y n ((pull ℓ p).obj K)) ∧
      ∀ [Surjective p] (n : ℤ), le ℓ X n K ↔ le ℓ Y n ((pull ℓ p).obj K)

end Langlands.Geometry.Perverse
