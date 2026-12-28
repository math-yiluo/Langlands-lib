import Langlands.Ngo.Support.LocalProductGenerators

/-! # Transport of the shear comparison to iterated pullbacks -/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj CategoryTheory.Functor
open Langlands.Ngo.Counting Langlands.Geometry.Perverse Langlands.GroupScheme

namespace Langlands.Ngo.Support

attribute [local instance 100001] adicDerived
  WeilConjectures.instEssentiallySmallProEt_weilConjectures
  AlgebraicGeometry.ProEtale.sheafBraidedCategory localCapMonoidal localCapShift capPullMonoidal

/-- The covered shear condition is invariant under an isomorphism of cap
pairings and under passage between composite and iterated pullback. -/
def CoveredTransportStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (K : Type u) [Field K] [Fact (ringChar K).Prime]
    [Fact (ringChar K ≠ ℓ)] (G : GroupScheme (Spec (.of K))) [IsProper G.X.hom] (e : ℕ),
    (∀ (H A H' A' : Db ℓ (point K).left) (c : H ⊗ A ⟶ A) (c' : H' ⊗ A' ⟶ A')
      (j : H ⟶ H') [IsIso j] (i : A ≅ A'),
      c ≫ i.hom = j ▷ A ≫ H' ◁ i.hom ≫ c' →
      (HasCoveredShear ℓ c G e ↔ HasCoveredShear ℓ c' G e)) ∧
    ∀ (X Y : Scheme.{u}) [TopologicalSpace.NoetherianSpace X] [TopologicalSpace.NoetherianSpace Y]
      (g : Y ⟶ X) (h : (point K).left ⟶ Y) (H A : Db ℓ X) (c : H ⊗ A ⟶ A),
      HasCoveredShear ℓ (pullCapAction ℓ (h ≫ g) c) G e ↔
        HasCoveredShear ℓ (pullCapAction ℓ h (pullCapAction ℓ g c)) G e

end Langlands.Ngo.Support
