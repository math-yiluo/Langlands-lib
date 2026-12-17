import Langlands.Geometry.Perverse.Basic
import WeilConjectures.PoincareDuality.Verdier

/-! # Testing middle bounds by Verdier duality -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory MonoidalCategory
open scoped CategoryTheory.Obj
open AlgebraicGeometry.ProEtale.CondensedRing

namespace Langlands.Geometry.Perverse

attribute [local instance 30000] adicDerived

/-- The tensor test for the middle upper bound in degree `n`. -/
def DualizingTest {F : Type u} [Field F] [Fact (ringChar F).Prime] (ℓ : ℕ) [Fact ℓ.Prime]
    [Fact (ringChar F ≠ ℓ)] (X : Over (Spec (.of F))) [LocallyOfFiniteType X.hom]
    [QuasiCompact X.hom] [IsSeparated X.hom] (n : ℤ) (K : Db ℓ X.left) : Prop :=
  ∀ A : Db ℓ X.left, le ℓ X.left (-n - 1) A → ∀ f : A ⊗ K ⟶ dualizingComplex ℓ X, f = 0

/-- The middle upper bound is equivalent to the tensor test. Verdier duality
exchanges upper and lower middle bounds, reversing degrees. -/
def MiddleDualityStatement : Prop :=
  ∀ (F : Type u) [Field F] [PerfectField F] [Fact (ringChar F).Prime]
    (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar F ≠ ℓ)] (X : Over (Spec (.of F)))
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
    (n : ℤ) (K : Db ℓ X.left),
    (le ℓ X.left n K ↔ DualizingTest ℓ X n K) ∧
    (le ℓ X.left n K ↔ ge ℓ X.left (-n) (verdierDual ℓ (X := X) K)) ∧
    (ge ℓ X.left n K ↔ le ℓ X.left (-n) (verdierDual ℓ (X := X) K))

end Langlands.Geometry.Perverse
