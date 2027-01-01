import Langlands.Ngo.Support.RankedPolarizedCaps
import Langlands.Ngo.Nonstandard.ShiftedPointedCaps

/-! # Support freeness from polarized cap models at generic points -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

universe u
open CategoryTheory MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj ENat

namespace Langlands.Ngo.Support
open Geometry.Perverse Nonstandard Langlands.AlgebraicGeometry

attribute [local instance 100001] adicDerived
  WeilConjectures.instEssentiallySmallProEt_weilConjectures
  AlgebraicGeometry.ProEtale.sheafBraidedCategory localCapMonoidal

/-- Strict comparisons are required only for proper inclusions of supports.
At each generic point the exterior algebra has the prescribed number of
radical quotient generators. -/
def RankedFreeActionStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (K : Type u) [Field K], IsFiniteOrGeometric K → ringChar K ≠ ℓ →
    ∀ (X U : Scheme.{u}) [TopologicalSpace.NoetherianSpace X] [IrreducibleSpace X]
      (π : X ⟶ Spec (.of K)) [LocallyOfFiniteType π] [QuasiCompact π] (b d : ℕ),
      topologicalKrullDim X = (b : ℕ∞) →
    ∀ (h : HasMiddleCut ℓ X 0) (j : U ⟶ X) (H A C : Db ℓ X) (c : H ⊗ A ⟶ A)
      (e : Retract C A) (ω : CondensedQbarPairing ℓ X ((ordinary ℓ X (-1)).obj H)),
      IsAlternatingCoefficientPairing ℓ X _ ω → SplitPerverseDegrees ℓ h A →
      VanishingSteps ℓ X h C → H ◁ (e.r ≫ e.i) ≫ c = c ≫ (e.r ≫ e.i) →
      HasWeightedGenericColumns h c e ω j →
    ∀ (x : Nonstandard.meetingSupports h C j → X) (z δ : Nonstandard.meetingSupports h C j → ℕ),
      (∀ i, IsGenericPoint (x i) i.val) → (∀ i, topologicalKrullDim i.val = (z i : ℕ∞)) →
      (∀ i, HasShiftedCapChart h C (x i) (-(z i : ℤ))) →
      (∀ i, HasRankedCapModelAt c ω (x i) (2 * (d - δ i))) →
      ∀ i, FreeSupportAction ℓ h C i.val (z i) d (δ i)

end Langlands.Ngo.Support
