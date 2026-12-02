import Langlands.Correspondence.Laumon.NearbyCycleContinuity

/-!
# Rational nearby stalks from the finite levels

This module states the rational nearby-cycle clause of `AdicNearbyVanishingStalkStatement`
as a consequence of `FiniteNearbyVanishingStalkActionStatement`.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry

open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric

attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing

/-- The finite-level stalk statement implies that each rational nearby stalk at the lift of a
rational point of a finite-type chart has a continuous model over a finite extension of `ℚ_ℓ`. -/
def RationalNearbyStalkReductionStatement : Prop :=
  FiniteNearbyVanishingStalkActionStatement.{u} →
  ∀ (k : Type u) [Field k] [Finite k] (X : Scheme.{u}) (f : X ⟶ Spec (.of (endRing k)))
    [LocallyOfFiniteType f] [QuasiCompact f] (ℓ : ℕ) [Fact ℓ.Prime], ringChar k ≠ ℓ →
    ∀ (x₀ : Spec (.of k) ⟶ X) (hx₀ : x₀ ≫ f = Spec.map (CommRingCat.ofHom (endResidue k))),
      ∀ K : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
          (condensedRingObj (Profinite.padicAlgClRingObj ℓ) X)),
        boundedConstructible (condensedRingObj (Profinite.padicAlgClRingObj ℓ) X) K →
        ∀ n : ℤ, IsContinuousFiniteModelStalk ℓ
          (nearbyStalkCohomology (Profinite.padicAlgClRingObj ℓ)
            (ι := endStrictRingHom k) f K (rationalStrictChartPoint (f := f) x₀ hx₀) n)
          (fun σ : Gal(endGenericClosure k/endField k) =>
            (DerivedCategory.homologyFunctor _ n).map
              (rationalNearbyStalkAction (Profinite.padicAlgClRingObj ℓ) K x₀ hx₀ σ))

end Langlands.Henniart.Laumon
