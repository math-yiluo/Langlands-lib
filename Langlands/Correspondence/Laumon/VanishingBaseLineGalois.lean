import Langlands.Correspondence.Laumon.VanishingBaseLineGaloisTwist
import Langlands.Correspondence.Laumon.ChartConeMapExchange
import Langlands.Correspondence.Laumon.VanishingCyclesMapsReduction

/-!
# Equivariance of the twists of vanishing cycles by complexes from the base
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Pretriangulated MonoidalCategory
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

open Langlands.DerivedCone Langlands.DerivedTensorCone

section Galois

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of (endRing k)))
  (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
  (h : StrictTraitGenericPointsWeaklyEtaleStatement.{u})
  (W₀ : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (Spec (.of k)))
    Ab.{u + 1}) (condensedRingObj Λ (Spec (.of k)))))

set_option maxHeartbeats 1000000 in
/-- **The twist of vanishing cycles is equivariant.** For dualizable `W` on the strict chart and
every Galois automorphism `σ`, the twist `vanishingBaseLineTwist` takes the arithmetic action on
`Φ(B ⊗ W₀|_X)` of the system of transported maps of the strict-chart cones to the tensor product of
the action on `Φ(B)` and the action `specialFibreAction` on `Li^* W`. -/
theorem vanishingBaseLineTwist_galois
    (coeff : ∀ {Λ Λ' : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}} [MonObj Λ]
      [IsCommMonObj Λ] [MonObj Λ'] [IsCommMonObj Λ'] (a : Λ ⟶ Λ') [IsMonHom a]
      (K : DerivedCategory (CategoryTheory.Mod
        (Sheaf (Scheme.ProEt.topology (strictChart (endStrictRingHom k) f)) Ab.{u + 1})
          (condensedRingObj Λ (strictChart (endStrictRingHom k) f)))),
      (L(Mod.extendScalars (coefficientMap a (strictChartSpecial (endStrictRingHom k) f)))).obj
          ((chartSpecializationCone Λ f h).functor.obj K) ⟶
        (chartSpecializationCone Λ' f h).functor.obj
          ((L(Mod.extendScalars (coefficientMap a (strictChart (endStrictRingHom k) f)))).obj K))
    (hW : IsDualizable (strictBaseLine f Λ W₀))
    (B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj Λ X)))
    (σ : Gal(endGenericClosure k/endField k))
    (hσ : (strictRingGalois σ).comp (endStrictRingHom k) = endStrictRingHom k) :
    L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧).map (vanishingBaseLineTwist f Λ h W₀ B) ≫
        (Functor.Monoidal.μIso L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧)
          (vanishingCycles Λ (ι := endStrictRingHom k) f B)
          (L(((traitNearbyModel (endStrictRingHom k) f).i)^*⟦Λ⟧).obj
            (strictBaseLine f Λ W₀))).inv ≫
        ((chartConeSystem f h coeff).toMaps.act Λ B σ hσ ⊗ₘ
          specialFibreAction Λ f (chartBaseLine f Λ W₀) σ hσ) =
      (chartConeSystem f h coeff).toMaps.act Λ (B ⊗ chartBaseLine f Λ W₀) σ hσ ≫
        vanishingBaseLineTwist f Λ h W₀ B := by
  have : MorphismProperty.ContainsIdentities (@WeaklyEtale : MorphismProperty Scheme.{u}) :=
    MorphismProperty.IsMultiplicative.toContainsIdentities
  have : WeaklyEtale (traitNearbyModelGalois f σ hσ).total :=
    haveI := isIso_strictChartGalois (f := f) σ hσ
    MorphismProperty.of_isIso @WeaklyEtale (strictChartGalois f σ hσ)
  hkapply tensorTwist_galois_of_eq f Λ h W₀ (by kexact hW) B σ hσ using
    chartActTriangle_hom₃_eq_galoisExchange Λ f σ hσ h B,
    chartActTriangle_hom₃_eq_galoisExchange Λ f σ hσ h (B ⊗ chartBaseLine f Λ W₀)

end Galois

end Langlands.Henniart.Laumon
