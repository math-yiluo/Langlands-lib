import Langlands.Geometry.Perverse.Basic
import Mathlib.CategoryTheory.Simple
import Mathlib.Algebra.Homology.ShortComplex.ShortExact

/-! # Induction by simple perverse sheaves and extensions -/

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace Langlands.Geometry.Perverse

/-- Induction by finite extensions of simple objects. -/
def LengthInduction (C : Type*) [Category* C] [HasZeroMorphisms C] : Prop :=
  ∀ P : C → Prop,
    (∀ K, IsZero K → P K) →
    (∀ K, Simple K → P K) →
    (∀ K L, (K ≅ L) → P K → P L) →
    (∀ S : ShortComplex C, S.ShortExact → P S.X₁ → P S.X₃ → P S.X₂) →
    ∀ K, P K

/-- Every middle perverse sheaf is a finite extension of simple objects. -/
def FiniteLengthStatement : Prop :=
  ∀ (F : Type u) [Field F], IsFiniteOrGeometric F →
  ∀ (ℓ : ℕ) [Fact ℓ.Prime], ringChar F ≠ ℓ →
  ∀ (X : Scheme.{u}) (a : X ⟶ Spec (.of F)) [LocallyOfFiniteType a] [QuasiCompact a],
    LengthInduction (Heart ℓ X)

end Langlands.Geometry.Perverse
