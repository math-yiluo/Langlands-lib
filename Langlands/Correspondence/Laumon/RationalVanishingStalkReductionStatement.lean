import Langlands.Correspondence.Laumon.NearbyCycleContinuity

/-!
# Rational vanishing stalks for a compatible system

This module states the rational vanishing-cycle clause of `AdicNearbyVanishingStalkStatement`
for any compatible system whose finite stalks are finite and have continuous actions.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry

open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric

attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing

/-- The arithmetic rational vanishing stalk has a continuous model over a finite extension
of `ℚ_ℓ` for every compatible system with finite and continuous stalks at finite levels. -/
def RationalVanishingStalkReductionStatement : Prop :=
  ∀ (k : Type u) [Field k] [Finite k] (X : Scheme.{u}) (f : X ⟶ Spec (.of (endRing k)))
    [LocallyOfFiniteType f] [QuasiCompact f]
    (S : VanishingCyclesMaps (endStrictRingHom k) f),
    S.IsSystem → IsFiniteVanishingStalkContinuous S →
      ∀ (ℓ : ℕ) [Fact ℓ.Prime], ringChar k ≠ ℓ →
        ∀ (x₀ : Spec (.of k) ⟶ X) (hx₀ : x₀ ≫ f = Spec.map (CommRingCat.ofHom (endResidue k)))
          (K : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
            (condensedRingObj (Profinite.padicAlgClRingObj ℓ) X))),
          boundedConstructible (condensedRingObj (Profinite.padicAlgClRingObj ℓ) X) K →
          ∀ n : ℤ, IsContinuousFiniteModelStalk ℓ
            (pointStalkCohomology (Profinite.padicAlgClRingObj ℓ) f
              (vanishingCycles (Profinite.padicAlgClRingObj ℓ) (ι := endStrictRingHom k) f K)
              (rationalStrictChartPoint (f := f) x₀ hx₀) n)
            (fun σ : Gal(endGenericClosure k/endField k) =>
              (DerivedCategory.homologyFunctor _ n).map
                (rationalPointStalkAction (Profinite.padicAlgClRingObj ℓ)
                  (vanishingCycles (Profinite.padicAlgClRingObj ℓ) (ι := endStrictRingHom k) f K)
                  (S.act (Profinite.padicAlgClRingObj ℓ) K) x₀ hx₀ σ))

end Langlands.Henniart.Laumon
