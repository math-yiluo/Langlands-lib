import Langlands.Correspondence.Laumon.ChartConeGaloisTensor
import Langlands.Correspondence.Laumon.VanishingBaseLineTwist

/-!
# Galois intertwining of the tensor twist of the strict-chart cones
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Pretriangulated MonoidalCategory

open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian
attribute [-instance] AlgebraicGeometry.ProEtale.ModuleRingedComparison.compactInternalHasDerivedCategory
  AlgebraicGeometry.ProEtale.ModuleRingedComparison.compactInternalDerivedCategory
  AlgebraicGeometry.ProEtale.ModuleRingedComparison.compactInternalDerivedMonoidal
  AlgebraicGeometry.ProEtale.ModuleRingedComparison.compactInternalDerivedMonoidalStruct
attribute [-instance] CategoryTheory.Mod.instPreadditive
attribute [-instance] AlgebraicGeometry.ProEtale.ModuleRingedComparison.internalPullMonoidal

namespace Langlands.Henniart.Laumon

open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing

open Langlands.DerivedCone Langlands.DerivedTensorCone

attribute [local instance 50000] derivedTensorMonoidalUpperStar

section Galois

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of (endRing k)))
  (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
  (h : StrictTraitGenericPointsWeaklyEtaleStatement.{u})
  (W₀ : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (Spec (.of k)))
    Ab.{u + 1}) (condensedRingObj Λ (Spec (.of k)))))

set_option maxHeartbeats 1000000 in
/-- **Galois intertwining of the tensor twist.** For dualizable `W` on the strict chart, a Galois
automorphism `σ` and maps `a`, `a₀` on the cones of `B^nr` and `(B ⊗ W₀|_X)^nr` given by the exchange
of the cone triangles along `σ` followed by the cone maps of the composition isomorphisms, the twist
`tensorTwist` of the strict-chart cones intertwines the transported map of `a₀` with the tensor
product of the transported map of `a` and the action `Ls^* Li^* W ⟶ Li^* W`. -/
theorem tensorTwist_galois_of_eq (hW : IsDualizable (strictBaseLine f Λ W₀))
    (B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj Λ X)))
    (σ : Gal(endGenericClosure k/endField k))
    (hσ : (strictRingGalois σ).comp (endStrictRingHom k) = endStrictRingHom k)
    [WeaklyEtale (traitNearbyModelGalois f σ hσ).total]
    {a : (L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧).mapTriangle.obj
        ((chartSpecializationCone Λ f h).triangle
          (strictChartPullback Λ (endStrictRingHom k) f B))).obj₃ ⟶
      ((chartSpecializationCone Λ f h).triangle
        (strictChartPullback Λ (endStrictRingHom k) f B)).obj₃}
    {a₀ : (L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧).mapTriangle.obj
        ((chartSpecializationCone Λ f h).triangle
          (strictChartPullback Λ (endStrictRingHom k) f (B ⊗ chartBaseLine f Λ W₀)))).obj₃ ⟶
      ((chartSpecializationCone Λ f h).triangle
        (strictChartPullback Λ (endStrictRingHom k) f (B ⊗ chartBaseLine f Λ W₀))).obj₃}
    (ha : a = ((derivedConeTriangleExchange
          (genUnit Λ (traitNearbyModel (endStrictRingHom k) f).i
            (traitNearbyModel (endStrictRingHom k) f).j)
          (genUnit Λ (traitNearbyModel (endStrictRingHom k) f).i
            (traitNearbyModel (endStrictRingHom k) f).j)
          (((traitNearbyModelGalois f σ hσ).total)^*⟦Λ⟧) ((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧)
          (upperStarSquareComparison Λ (traitNearbyModelGalois f σ hσ).commSq_i).hom
          (unitExchangeSnd
            (upperStarLowerStarAdjunction Λ (traitNearbyModel (endStrictRingHom k) f).j)
            (upperStarLowerStarAdjunction Λ (traitNearbyModel (endStrictRingHom k) f).j)
            (upperStarSquareComparison Λ (traitNearbyModelGalois f σ hσ).commSq_i).hom
            (upperStarSquareComparison Λ (traitNearbyModelGalois f σ hσ).commSq_j))
          (unitExchange_comm _ _ _ _) (upperStarQIso Λ (traitNearbyModelGalois f σ hσ).total)
          (upperStarQIso Λ (strictChartSpecialGalois f σ hσ))).app
          (strictChartPullback Λ (endStrictRingHom k) f B)).hom₃ ≫
        ((derivedConeTriangle (genUnit Λ (traitNearbyModel (endStrictRingHom k) f).i
          (traitNearbyModel (endStrictRingHom k) f).j)).map
          ((leftDerivedUpperStarCompOfEq Λ (strictChartGalois_projection σ hσ)).inv.app B)).hom₃)
    (ha₀ : a₀ = ((derivedConeTriangleExchange
          (genUnit Λ (traitNearbyModel (endStrictRingHom k) f).i
            (traitNearbyModel (endStrictRingHom k) f).j)
          (genUnit Λ (traitNearbyModel (endStrictRingHom k) f).i
            (traitNearbyModel (endStrictRingHom k) f).j)
          (((traitNearbyModelGalois f σ hσ).total)^*⟦Λ⟧) ((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧)
          (upperStarSquareComparison Λ (traitNearbyModelGalois f σ hσ).commSq_i).hom
          (unitExchangeSnd
            (upperStarLowerStarAdjunction Λ (traitNearbyModel (endStrictRingHom k) f).j)
            (upperStarLowerStarAdjunction Λ (traitNearbyModel (endStrictRingHom k) f).j)
            (upperStarSquareComparison Λ (traitNearbyModelGalois f σ hσ).commSq_i).hom
            (upperStarSquareComparison Λ (traitNearbyModelGalois f σ hσ).commSq_j))
          (unitExchange_comm _ _ _ _) (upperStarQIso Λ (traitNearbyModelGalois f σ hσ).total)
          (upperStarQIso Λ (strictChartSpecialGalois f σ hσ))).app
          (strictChartPullback Λ (endStrictRingHom k) f (B ⊗ chartBaseLine f Λ W₀))).hom₃ ≫
        ((derivedConeTriangle (genUnit Λ (traitNearbyModel (endStrictRingHom k) f).i
          (traitNearbyModel (endStrictRingHom k) f).j)).map
          ((leftDerivedUpperStarCompOfEq Λ (strictChartGalois_projection σ hσ)).inv.app
            (B ⊗ chartBaseLine f Λ W₀))).hom₃) :
    L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧).map
        (tensorTwist (chartConeTriangleπ₁Iso Λ f) (chartConeTriangleπ₂Iso Λ f h)
          (chartConeTriangle_mor₁ Λ f h) (chartVanishingTriangle_distinguished Λ f)
          (chartConeTensorHom Λ (ι := endStrictRingHom k) f)
          (strictChartPullback Λ (endStrictRingHom k) f B) (strictBaseLine f Λ W₀)
          (Functor.Monoidal.μIso L((strictChartProjection (endStrictRingHom k) f)^*⟦Λ⟧) B
            (chartBaseLine f Λ W₀)).inv) ≫
        (Functor.Monoidal.μIso L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧)
          (vanishingCycles Λ (ι := endStrictRingHom k) f B)
          (L(((traitNearbyModel (endStrictRingHom k) f).i)^*⟦Λ⟧).obj
            (strictBaseLine f Λ W₀))).inv ≫
        ((chartSpecializationCone Λ f h).transportHom
            (chartVanishingTriangle_distinguished Λ (ι := endStrictRingHom k) f)
            (chartSpecializationCone Λ f h)
            (chartVanishingTriangle_distinguished Λ (ι := endStrictRingHom k) f)
            L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧) a ⊗ₘ
          ((pullbackSquareComparison Λ (traitNearbyModelGalois f σ hσ).commSq_i).hom.app
              (strictBaseLine f Λ W₀) ≫
            L(((traitNearbyModel (endStrictRingHom k) f).i)^*⟦Λ⟧).map
              ((leftDerivedUpperStarCompOfEq Λ (strictChartGalois_projection σ hσ)).inv.app
                (chartBaseLine f Λ W₀)))) =
      (chartSpecializationCone Λ f h).transportHom
          (chartVanishingTriangle_distinguished Λ (ι := endStrictRingHom k) f)
          (chartSpecializationCone Λ f h)
          (chartVanishingTriangle_distinguished Λ (ι := endStrictRingHom k) f)
          L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧) a₀ ≫
        tensorTwist (chartConeTriangleπ₁Iso Λ f) (chartConeTriangleπ₂Iso Λ f h)
          (chartConeTriangle_mor₁ Λ f h) (chartVanishingTriangle_distinguished Λ f)
          (chartConeTensorHom Λ (ι := endStrictRingHom k) f)
          (strictChartPullback Λ (endStrictRingHom k) f B) (strictBaseLine f Λ W₀)
          (Functor.Monoidal.μIso L((strictChartProjection (endStrictRingHom k) f)^*⟦Λ⟧) B
            (chartBaseLine f Λ W₀)).inv := by
  subst ha ha₀
  hkapply @tensorTwist_intertwining using
    genMapExchange_compOfEq_map_hom₃ Λ (traitNearbyModel (endStrictRingHom k) f).i
      (traitNearbyModel (endStrictRingHom k) f).j (traitNearbyModel (endStrictRingHom k) f).i
      (traitNearbyModel (endStrictRingHom k) f).j (traitNearbyModelGalois f σ hσ).commSq_i
      (traitNearbyModelGalois f σ hσ).commSq_j (strictChartGalois_projection σ hσ) B
      (chartBaseLine f Λ W₀),
    genMapExchange_compOfEq_tensor_hom₃ Λ (traitNearbyModel (endStrictRingHom k) f).i
      (traitNearbyModel (endStrictRingHom k) f).j (traitNearbyModel (endStrictRingHom k) f).i
      (traitNearbyModel (endStrictRingHom k) f).j (traitNearbyModelGalois f σ hσ).commSq_i
      (traitNearbyModelGalois f σ hσ).commSq_j (strictChartGalois_projection σ hσ) B
      (chartBaseLine f Λ W₀),
    isIso_tensorComparison_hom₃ (chartConeTriangleπ₁Iso Λ f)
      (chartConeTriangleπ₂Iso Λ f h) (chartConeTensorHom Λ (ι := endStrictRingHom k) f)
      (strictChartPullback Λ (endStrictRingHom k) f B) (strictBaseLine f Λ W₀)
      (Functor.Monoidal.μIso L(((traitNearbyModel (endStrictRingHom k) f).i)^*⟦Λ⟧)
        (strictChartPullback Λ (endStrictRingHom k) f B) (strictBaseLine f Λ W₀))
      ((traitNearbyModel (endStrictRingHom k) f).nearbyCyclesTwistIso Λ hW (Iso.refl _)
        (strictChartPullback Λ (endStrictRingHom k) f B)).symm
      (by kexact chartConeTensorHom_hom₁ Λ (ι := endStrictRingHom k) f
            (strictChartPullback Λ (endStrictRingHom k) f B) (strictBaseLine f Λ W₀))
      (by kexact chartConeTensorHom_hom₂_eq f Λ h hW
            (strictChartPullback Λ (endStrictRingHom k) f B))

end Galois

end Langlands.Henniart.Laumon
