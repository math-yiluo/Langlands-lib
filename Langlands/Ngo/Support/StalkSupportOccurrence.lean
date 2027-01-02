import Langlands.Ngo.Support.SupportSplitting

/-! # Reading off a support from the top allowed stalk degree -/

noncomputable section
set_option autoImplicit false

universe u
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj ENat
open Langlands.Geometry.Perverse

namespace Langlands.Ngo.Support

attribute [local instance 30000] adicDerived

/-- The degree indexed by the dimension of the point closure detects its
exact support, also for a retract of a complex with split perverse degrees. -/
def StalkSupportOccurrenceStatement : Prop :=
  ∀ (K : Type u) [Field K], IsFiniteOrGeometric K →
    ∀ (ℓ : ℕ) [Fact ℓ.Prime], ringChar K ≠ ℓ →
    ∀ (X : Scheme.{u}) [TopologicalSpace.NoetherianSpace X]
      (π : X ⟶ Spec (.of K)) [LocallyOfFiniteType π] [QuasiCompact π]
      (x : X) (z : ℕ), topologicalKrullDim (closure ({x} : Set X)) = (z : ℕ∞) →
      (∀ T : Heart ℓ X, Simple T →
        (¬ IsZero ((stalk ℓ X x (-(z : ℤ))).obj T.obj) ↔
          closedSupport ℓ T.obj = closure ({x} : Set X))) ∧
      ∀ (h : HasMiddleCut ℓ X 0) (A C : Db ℓ X), SplitPerverseDegrees ℓ h A →
        Nonempty (Retract C A) → ∀ n : ℤ,
          n ∈ supportOccurrences ℓ h C (closure ({x} : Set X)) ↔
            ¬ IsZero ((stalk ℓ X x (-(z : ℤ))).obj ((perverseCohomology ℓ X h n).obj C).obj)

end Langlands.Ngo.Support
