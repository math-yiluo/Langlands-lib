import Langlands.Correspondence.Laumon.ChartConeMapEquivariance
import Langlands.Correspondence.Laumon.VanishingCyclesMapsReduction
import Langlands.CategoryTheory.FunctorialConeIntertwining

/-!
# The weakly étale exchange of the chosen vanishing-cycles triangles

For a weakly étale map `u : X₁ ⟶ X₂` over `Spec A`, the exchange `chartMapTriangle` of the
specialization-cone triangles (module `Langlands.Correspondence.Laumon.ChartConeMapTriangle`) is
carried to the chosen vanishing-cycles triangles `chartVanishingTriangle` by the comparison
isomorphisms of `FunctorialCone`: `exists_chartVanishingTriangle_mapExchange` gives a morphism
from the pullback of the chosen triangle of `K` on `X₂^nr` along the map of special fibres to the
chosen triangle of the pullback of `K` on `X₁^nr`, whose first two components are the pullback
comparison of the special fibres and the pullback exchange of nearby cycles, and whose third
component `chartVanishingMapExchange` is an isomorphism (`isIso_chartVanishingMapExchange`).

`chartVanishingMapExchange_galois` transports the Galois equivariance
`chartMapExchange_hom₃_galois` (module `Langlands.Correspondence.Laumon.ChartConeMapEquivariance`)
to the chosen vanishing cycles, with the actions and maps that `VanishingCyclesConeSystem.toMaps`
transports from the cones: the abstract transport is
`FunctorialCone.transportHom_intertwining_ofTriangleFunctor` (module
`Langlands.CategoryTheory.FunctorialConeIntertwining`). The pullback comparison of the square of
special fibres is first replaced by a variable (`generalize_app`), so that the kernel checks the
application without unfolding it.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Pretriangulated MonoidalCategory

open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric

attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing

open Langlands.CategoryTheory (FunctorialCone)

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
  {k : Type u} [Field k] {A : Type u} [CommRing A] (ι : A →+* endStrictRing k)
  {X₁ X₂ : Scheme.{u}} {f₁ : X₁ ⟶ Spec (.of A)} {f₂ : X₂ ⟶ Spec (.of A)}
  (u : X₁ ⟶ X₂) (hu : u ≫ f₂ = f₁) [WeaklyEtale u]
  (h : StrictTraitGenericPointsWeaklyEtaleStatement.{u})

/-- The third component of the weakly étale exchange of the chosen vanishing-cycles triangles:
the transport of the third component of `chartMapExchange` to the chosen cones. -/
def chartVanishingMapExchange
    (K : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (strictChart ι f₂))
      Ab.{u + 1}) (condensedRingObj Λ (strictChart ι f₂)))) :
    L((strictChartSpecialMap ι u hu)^*⟦Λ⟧).obj (chartVanishingCycles Λ f₂ K) ⟶
      chartVanishingCycles Λ f₁ (L((strictChartMap ι u hu)^*⟦Λ⟧).obj K) :=
  (chartSpecializationCone Λ f₂ h).transportHom (chartVanishingTriangle_distinguished Λ (ι := ι) f₂)
    (chartSpecializationCone Λ f₁ h) (chartVanishingTriangle_distinguished Λ (ι := ι) f₁)
    L((strictChartSpecialMap ι u hu)^*⟦Λ⟧) ((chartMapExchange Λ ι u hu).app K).hom₃

/-- **The weakly étale exchange of vanishing-cycles triangles.** For a weakly étale map of charts,
the pullback of the chosen vanishing-cycles triangle of `K` along the map of special fibres maps to
the chosen vanishing-cycles triangle of the pullback of `K`, by a morphism whose first two
components are the pullback comparison of the special fibres and the pullback exchange of nearby
cycles, and whose third component is `chartVanishingMapExchange`. -/
theorem exists_chartVanishingTriangle_mapExchange
    (K : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (strictChart ι f₂))
      Ab.{u + 1}) (condensedRingObj Λ (strictChart ι f₂)))) :
    ∃ t : (L((strictChartSpecialMap ι u hu)^*⟦Λ⟧)).mapTriangle.obj
        (chartVanishingTriangle Λ f₂ K) ⟶
      chartVanishingTriangle Λ f₁ (L((strictChartMap ι u hu)^*⟦Λ⟧).obj K),
      t.hom₁ = (pullbackSquareComparison Λ (traitNearbyModelMap ι u hu).commSq_i).hom.app K ∧
        t.hom₂ = ((traitNearbyModelMap ι u hu).pullbackExchange Λ).app K ∧
        t.hom₃ = chartVanishingMapExchange Λ ι u hu h K := by
  obtain ⟨θ', h₁, h₂, h₃⟩ := (chartSpecializationCone Λ f₂ h).exists_mapTriangle_hom_transportHom
    (chartVanishingTriangle_distinguished Λ (ι := ι) f₂) (chartSpecializationCone Λ f₁ h)
    (chartVanishingTriangle_distinguished Λ (ι := ι) f₁) L((strictChartSpecialMap ι u hu)^*⟦Λ⟧)
    (chartMapTriangle Λ ι u hu h K)
  exact ⟨θ', h₁.trans (chartMapTriangle_hom₁ Λ ι u hu h K),
    h₂.trans (chartMapTriangle_hom₂ Λ ι u hu h K),
    h₃.trans (congrArg ((chartSpecializationCone Λ f₂ h).transportHom
      (chartVanishingTriangle_distinguished Λ (ι := ι) f₂) (chartSpecializationCone Λ f₁ h)
      (chartVanishingTriangle_distinguished Λ (ι := ι) f₁) L((strictChartSpecialMap ι u hu)^*⟦Λ⟧))
      (chartMapTriangle_hom₃ Λ ι u hu h K))⟩


/-- The third component of the weakly étale exchange of vanishing-cycles triangles is an
isomorphism. -/
theorem isIso_chartVanishingMapExchange
    (K : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (strictChart ι f₂))
      Ab.{u + 1}) (condensedRingObj Λ (strictChart ι f₂)))) :
    IsIso (chartVanishingMapExchange Λ ι u hu h K) := by
  have hc : IsIso ((chartMapExchange Λ ι u hu).app K).hom₃ :=
    (chartMapTriangle_hom₃ Λ ι u hu h K) ▸ isIso_chartMapTriangle_hom₃ Λ ι u hu h K
  unfold chartVanishingMapExchange FunctorialCone.transportHom
  exact IsIso.comp_isIso'
    (Iso.isIso_hom (L((strictChartSpecialMap ι u hu)^*⟦Λ⟧).mapIso
      ((chartSpecializationCone Λ f₂ h).thirdIso _)))
    (IsIso.comp_isIso' hc (Iso.isIso_inv ((chartSpecializationCone Λ f₁ h).thirdIso _)))

section Galois

variable (σ : Gal(endGenericClosure k/endField k)) (hσ : (strictRingGalois σ).comp ι = ι)

set_option maxHeartbeats 400000 in
/-- **Galois equivariance of the exchange of the chosen vanishing-cycles triangles.** The third
component `chartVanishingMapExchange` of the weakly étale exchange at `B^nr`, followed by the map of
the chosen vanishing cycles induced by `L(sT)^* B^nr ⟶ (Lu^* B)^nr`, intertwines the transported
actions of `σ` on the chosen vanishing cycles of the two strict charts, through the pullback
comparison of the square of special fibres and Galois automorphisms. -/
theorem chartVanishingMapExchange_galois
    (B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X₂) Ab.{u + 1})
      (condensedRingObj Λ X₂))) :
    L((strictChartSpecialGalois f₁ σ hσ)^*⟦Λ⟧).map
        (chartVanishingMapExchange Λ ι u hu h (strictChartPullback Λ ι f₂ B)) ≫
      L((strictChartSpecialGalois f₁ σ hσ)^*⟦Λ⟧).map
        ((chartSpecializationCone Λ f₁ h).transportMap
          (chartVanishingTriangle_distinguished Λ (ι := ι) f₁)
          (strictChartMapPullbackHom Λ ι u hu B)) ≫
      (chartSpecializationCone Λ f₁ h).transportHom
        (chartVanishingTriangle_distinguished Λ (ι := ι) f₁) (chartSpecializationCone Λ f₁ h)
        (chartVanishingTriangle_distinguished Λ (ι := ι) f₁)
        L((strictChartSpecialGalois f₁ σ hσ)^*⟦Λ⟧)
        (chartActTriangle Λ f₁ h (L((u)^*⟦Λ⟧).obj B) σ hσ).hom₃ =
    (pullbackSquareComparison Λ (strictChartSpecialGaloisSquare ι u hu σ hσ).flip).hom.app
        (chartVanishingCycles Λ f₂ (strictChartPullback Λ ι f₂ B)) ≫
      L((strictChartSpecialMap ι u hu)^*⟦Λ⟧).map
        ((chartSpecializationCone Λ f₂ h).transportHom
          (chartVanishingTriangle_distinguished Λ (ι := ι) f₂) (chartSpecializationCone Λ f₂ h)
          (chartVanishingTriangle_distinguished Λ (ι := ι) f₂)
          L((strictChartSpecialGalois f₂ σ hσ)^*⟦Λ⟧) (chartActTriangle Λ f₂ h B σ hσ).hom₃) ≫
      chartVanishingMapExchange Λ ι u hu h (strictChartPullback Λ ι f₂ B) ≫
      (chartSpecializationCone Λ f₁ h).transportMap
        (chartVanishingTriangle_distinguished Λ (ι := ι) f₁)
        (strictChartMapPullbackHom Λ ι u hu B) := by
  have hmain := chartMapExchange_hom₃_galois Λ ι u hu σ hσ h B
  revert hmain
  generalize_app pullbackSquareComparison => q hq
  intro hmain
  exact FunctorialCone.transportHom_intertwining_ofTriangleFunctor (chartConeTriangle Λ f₂)
    (chartConeTriangleπ₁Iso Λ f₂) (chartConeTriangleπ₂Iso Λ f₂ h) (chartConeTriangle_mor₁ Λ f₂ h)
    (chartConeTriangle_distinguished Λ f₂) (chartVanishingTriangle_distinguished Λ (ι := ι) f₂)
    (chartConeTriangle Λ f₁) (chartConeTriangleπ₁Iso Λ f₁) (chartConeTriangleπ₂Iso Λ f₁ h)
    (chartConeTriangle_mor₁ Λ f₁ h) (chartConeTriangle_distinguished Λ f₁)
    (chartVanishingTriangle_distinguished Λ (ι := ι) f₁)
    L((strictChartSpecialGalois f₂ σ hσ)^*⟦Λ⟧) L((strictChartSpecialMap ι u hu)^*⟦Λ⟧)
    L((strictChartSpecialGalois f₁ σ hσ)^*⟦Λ⟧) L((strictChartMap ι u hu)^*⟦Λ⟧) q
    (chartMapExchange Λ ι u hu) (strictChartMapPullbackHom Λ ι u hu B)
    (chartActTriangle Λ f₂ h B σ hσ).hom₃ (chartActTriangle Λ f₁ h (L((u)^*⟦Λ⟧).obj B) σ hσ).hom₃
    hmain

end Galois

end Langlands.Henniart.Laumon
