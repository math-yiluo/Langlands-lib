import Langlands.Ngo.Support.LisseSpecialization
import Langlands.Ngo.Support.PolarizedCapTransport

/-! # Testing polarized cap models at closed points -/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry
open Langlands.Geometry.Perverse Langlands.AlgebraicGeometry Langlands.Ngo.Nonstandard

namespace Langlands.Ngo.Support

attribute [local instance 100001] adicDerived
  WeilConjectures.instEssentiallySmallProEt_weilConjectures
  AlgebraicGeometry.ProEtale.sheafBraidedCategory localCapMonoidal

/-- Closed points of the ambient scheme suffice to test the polarized
cap model on any locally closed subset. -/
def CapModelClosedTestStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (K : Type u) [Field K] [PerfectField K]
    (X : Scheme.{u}) [TopologicalSpace.NoetherianSpace X] (p : X ⟶ Spec (.of K))
    [LocallyOfFiniteType p] [QuasiCompact p] (H A : Db ℓ X) (c : H ⊗ A ⟶ A)
    (ω : CondensedQbarPairing ℓ X ((ordinary ℓ X (-1)).obj H)),
    IsAlternatingCoefficientPairing ℓ X _ ω →
    ∀ Z : Set X, IsLocallyClosed Z →
      (∀ t ∈ Z, IsClosed ({t} : Set X) → HasPolarizedCapModelAt c ω t) →
      ∀ s ∈ Z, HasPolarizedCapModelAt c ω s

end Langlands.Ngo.Support
