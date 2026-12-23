import Langlands.Ngo.Support.SplitLength
import Langlands.Ngo.Support.SupportSplitting
import Langlands.Ngo.Support.SupportRowLayers

/-! # Perverse summands indexed by exact support -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.ProEtale.CondensedRing
open Langlands.Geometry.Perverse

namespace Langlands.Ngo.Support

attribute [local instance 30000] adicDerived

/-- The closed supports of the simple constituents in all perverse degrees. -/
def occurringSupports (ℓ : ℕ) [Fact ℓ.Prime] {X : Scheme.{u}}
    [TopologicalSpace.NoetherianSpace X] (h : HasMiddleCut ℓ X 0) (C : Db ℓ X) :
    Set (Set X) :=
  {Z | (supportOccurrences ℓ h C Z).Nonempty}

/-- A finite sum of simple objects with the given exact closed support.
The empty sum is allowed. -/
def ExactSupportSum (ℓ : ℕ) [Fact ℓ.Prime] {X : Scheme.{u}}
    (Z : Set X) (K : Heart ℓ X) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (T : I → Heart ℓ X) (r : ∀ i, Retract (T i) K),
    RetractPartition r ∧ ∀ i, Simple (T i) ∧ closedSupport ℓ (T i).obj = Z

/-- A summand of a complex with split perverse degrees admits simultaneous
partitions of its perverse cohomology indexed by the occurring supports. -/
def SupportPartitionStatement : Prop :=
  ∀ (F : Type u) [Field F], IsFiniteOrGeometric F →
  ∀ (ℓ : ℕ) [Fact ℓ.Prime], ringChar F ≠ ℓ →
  ∀ (X : Scheme.{u}) [TopologicalSpace.NoetherianSpace X]
    (p : X ⟶ Spec (.of F)) [LocallyOfFiniteType p] [QuasiCompact p]
    (h : HasMiddleCut ℓ X 0) (A C : Db ℓ X), Retract C A → SplitPerverseDegrees ℓ h A →
    let I := occurringSupports ℓ h C
    let P := fun n => (perverseCohomology ℓ X h n).obj C
    ∃ (_ : Fintype I) (B : I → ℤ → Heart ℓ X) (r : ∀ t n, Retract (B t n) (P n)),
      PerversePartition ℓ r ∧ ∀ t, SupportPieces ℓ h C t.val (B t) ∧
        (∀ n, ExactSupportSum ℓ t.val (B t n)) ∧
        ∀ n, n ∈ supportOccurrences ℓ h C t.val ↔ ¬ IsZero (B t n)

end Langlands.Ngo.Support
