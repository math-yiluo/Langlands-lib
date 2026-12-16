import Langlands.Geometry.Perverse.Basic
import WeilConjectures.TraceFormula.Dualizing

/-! # A mixed ordinary and middle degree bound for maps to the dualizing complex -/

universe u

open AlgebraicGeometry CategoryTheory MonoidalCategory
open scoped CategoryTheory.Obj
open AlgebraicGeometry.ProEtale.CondensedRing

namespace Langlands.Geometry.Perverse

attribute [local instance 30000] adicDerived

/-- Vanishing for every tensor product with the given ordinary and middle bounds. -/
def DualizingBound {F : Type u} [Field F] [Fact (ringChar F).Prime] (ℓ : ℕ) [Fact ℓ.Prime]
    [Fact (ringChar F ≠ ℓ)] (X : Over (Spec (.of F))) [LocallyOfFiniteType X.hom]
    [QuasiCompact X.hom] [IsSeparated X.hom] (b n : ℤ) : Prop :=
  ∀ (B A : Db ℓ X.left), B.obj.IsLE b → le ℓ X.left n A →
    ∀ f : B ⊗ A ⟶ dualizingComplex' ℓ X, f = 0

/-- For a scheme of dimension at most `d`, the sum of the ordinary upper bound
on the first factor and the middle upper bound on the second need only be
strictly below `-d` to give vanishing against the dualizing complex. -/
def DualizingVanishingStatement : Prop :=
  ∀ (F : Type u) [Field F] [PerfectField F] [Fact (ringChar F).Prime]
    (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar F ≠ ℓ)] (X : Over (Spec (.of F)))
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom] (d : ℕ),
    topologicalKrullDim X.left ≤ (d : ℕ∞) →
    ∀ b n : ℤ, b + n < -(d : ℤ) → DualizingBound ℓ X b n

end Langlands.Geometry.Perverse
