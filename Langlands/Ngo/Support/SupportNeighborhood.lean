import Langlands.Ngo.Support.SupportPartition

/-! # Stalks on a dense open of each support -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Langlands.Geometry.Perverse

namespace Langlands.Ngo.Support

attribute [local instance 30000] adicDerived

/-- The chosen row detects the occurrence degrees. Away from it, only
strictly larger supports can contribute to the stalk filtration. -/
def SupportRowAt (ℓ : ℕ) [Fact ℓ.Prime] {X : Scheme.{u}}
    [TopologicalSpace.NoetherianSpace X] (h : HasMiddleCut ℓ X 0) (C : Db ℓ X)
    (B : occurringSupports ℓ h C → ℤ → Heart ℓ X)
    (i : occurringSupports ℓ h C) (z : ℕ) (y : X) : Prop :=
  Nontrivial (supportRow ℓ (B i) y (-(z : ℤ))) ∧
  (∀ n, ¬ IsZero ((stalk ℓ X y (-(z : ℤ))).obj (B i n).obj) ↔
    n ∈ supportOccurrences ℓ h C i.val) ∧
  ∀ t, ¬ i < t → ∀ m : ℤ, m ≠ -(z : ℤ) → ∀ n,
    IsZero ((stalk ℓ X y m).obj (B t n).obj)

/-- The stalk conditions for the support filtration hold throughout a
relative open neighborhood of each generic point. -/
def SupportNeighborhoodStatement : Prop :=
  ∀ (F : Type u) [Field F], IsFiniteOrGeometric F →
  ∀ (ℓ : ℕ) [Fact ℓ.Prime], ringChar F ≠ ℓ →
  ∀ (X : Scheme.{u}) [TopologicalSpace.NoetherianSpace X]
    (p : X ⟶ Spec (.of F)) [LocallyOfFiniteType p] [QuasiCompact p]
    (h : HasMiddleCut ℓ X 0) (C : Db ℓ X) [Finite (occurringSupports ℓ h C)]
    (B : occurringSupports ℓ h C → ℤ → Heart ℓ X),
    (∀ i n, ExactSupportSum ℓ i.val (B i n)) →
    (∀ i n, n ∈ supportOccurrences ℓ h C i.val ↔ ¬ IsZero (B i n)) →
    ∀ i, ∃ (x : X) (z : ℕ) (U : X.Opens), IsGenericPoint x i.val ∧
      topologicalKrullDim i.val = (z : ℕ∞) ∧ x ∈ U ∧
      ∀ y ∈ i.val ∩ (U : Set X), SupportRowAt ℓ h C B i z y

end Langlands.Ngo.Support
