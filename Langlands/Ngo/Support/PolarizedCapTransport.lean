import Langlands.Ngo.Support.ClosedPolarizedCaps
import Langlands.Ngo.Nonstandard.DerivedGerms

/-! # Transport of polarized cap models under specialization -/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry AlgebraicGeometry.Scheme
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedQbarGeometricEvaluation
open scoped CategoryTheory.Obj
open Langlands.Geometry.Perverse Langlands.AlgebraicGeometry Langlands.Ngo.Nonstandard

namespace Langlands.Ngo.Support

attribute [local instance 100001] adicDerived
  WeilConjectures.instEssentiallySmallProEt_weilConjectures
  AlgebraicGeometry.ProEtale.sheafBraidedCategory localCapMonoidal

/-- Move a cap product model from the special fibre to the general fibre.
The map on the coefficient space of the pairing need only be surjective. -/
def PolarizedCapTransportStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (X : Scheme.{u}) [TopologicalSpace.NoetherianSpace X]
    (H A : Db ℓ X) (c : H ⊗ A ⟶ A)
    (ω : CondensedQbarPairing ℓ X ((ordinary ℓ X (-1)).obj H)),
    IsAlternatingCoefficientPairing ℓ X _ ω →
    ∀ (s t : X) (f : residueProEtalePoint X s ⟶ residueProEtalePoint X t)
      (α : fiber ℓ X t ⟶ fiber ℓ X s), TransportsGeometricGerms ℓ X s t f α →
      Function.Surjective (α.app ((ordinary ℓ X (-1)).obj H)) →
      (∀ m : ℤ, Function.Bijective (α.app ((ordinary ℓ X m).obj A))) →
      HasPolarizedCapModelAt c ω t → HasPolarizedCapModelAt c ω s

end Langlands.Ngo.Support
