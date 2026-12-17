import Langlands.Geometry.Perverse.TStructureProof
import Mathlib.CategoryTheory.Idempotents.Basic

/-! # Boundedness and detection by middle perverse cohomology -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Idempotents
open scoped CategoryTheory.Obj

namespace Langlands.Geometry.Perverse

attribute [local instance 30000] adicDerived

/-- A bounded middle t-structure with both halves and isomorphisms detected
by the perverse cohomology functors. -/
def MiddleAmplitude (ℓ : ℕ) [Fact ℓ.Prime] (X : Scheme.{u})
    [TopologicalSpace.NoetherianSpace X] (h : HasMiddleCut ℓ X 0) : Prop :=
  (∀ K : Db ℓ X, (middleTStructure ℓ X h).bounded K) ∧
  (∀ (K : Db ℓ X) (n : ℤ),
    (le ℓ X n K ↔ ∀ i : ℤ, n < i → IsZero ((perverseCohomology ℓ X h i).obj K)) ∧
    (ge ℓ X n K ↔ ∀ i : ℤ, i < n → IsZero ((perverseCohomology ℓ X h i).obj K))) ∧
  ∀ (A B : Db ℓ X) (f : A ⟶ B), IsIso f ↔ ∀ i : ℤ, IsIso ((perverseCohomology ℓ X h i).map f)

/-- Perverse cohomology has finite amplitude and detects isomorphisms on
finite type schemes over the indicated fields. All idempotents split. -/
def MiddleAmplitudeStatement : Prop :=
  ∀ (F : Type u) [Field F], IsFiniteOrGeometric F →
  ∀ (ℓ : ℕ) [Fact ℓ.Prime], ringChar F ≠ ℓ →
  ∀ (X : Scheme.{u}) [TopologicalSpace.NoetherianSpace X]
    (a : X ⟶ Spec (.of F)) [LocallyOfFiniteType a] [QuasiCompact a],
    IsIdempotentComplete (Db ℓ X) ∧ ∃ h : HasMiddleCut ℓ X 0, MiddleAmplitude ℓ X h

end Langlands.Geometry.Perverse
