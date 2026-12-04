import Langlands.Correspondence.Laumon.ChartConeMapExchange
import Langlands.CategoryTheory.FunctorialConeMapExchange

/-!
# The weakly étale exchange of the specialization cones of two strict charts

For a weakly étale map `u : X₁ ⟶ X₂` over `Spec A`, the pullback of the specialization-cone
triangle `Li^* K ⟶ Ψ(K) ⟶ Φ'(K) ⟶` of a complex `K` on `X₂^nr` along the map of special fibres
maps to the specialization-cone triangle of the pullback of `K` to `X₁^nr`
(`chartMapTriangle`). Its first two components are the pullback comparison of the special fibres
and the pullback exchange of nearby cycles, and its third component is an isomorphism: nearby
cycles commute with weakly étale pullback (weil-conjectures's
`NearbyCyclesModel.Hom.isIso_pullbackExchange_of_weaklyEtale`).
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Pretriangulated MonoidalCategory

open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric

attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing

open Langlands.DerivedCone

open Langlands.CategoryTheory (FunctorialCone)

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
  {k : Type u} [Field k] {A : Type u} [CommRing A] (ι : A →+* endStrictRing k)
  {X₁ X₂ : Scheme.{u}} {f₁ : X₁ ⟶ Spec (.of A)} {f₂ : X₂ ⟶ Spec (.of A)}
  (u : X₁ ⟶ X₂) (hu : u ≫ f₂ = f₁) [WeaklyEtale u]
  (h : StrictTraitGenericPointsWeaklyEtaleStatement.{u})
  (K : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (strictChart ι f₂))
    Ab.{u + 1}) (condensedRingObj Λ (strictChart ι f₂))))

/-- The morphism from the pullback of the specialization-cone triangle of `K` on `X₂^nr` along the
map of special fibres to the specialization-cone triangle of the pullback of `K` to `X₁^nr`. -/
def chartMapTriangle :
    (L((strictChartSpecialMap ι u hu)^*⟦Λ⟧)).mapTriangle.obj
        ((chartSpecializationCone Λ f₂ h).triangle K) ⟶
      (chartSpecializationCone Λ f₁ h).triangle (L((strictChartMap ι u hu)^*⟦Λ⟧).obj K) :=
  FunctorialCone.mapExchangeTriangle
    (catD := ModuleRingedComparison.compactInternalDerivedCategory Λ (strictChartSpecial ι f₂))
    (catD' := ModuleRingedComparison.compactInternalDerivedCategory Λ (strictChartSpecial ι f₁))
    (chartConeTriangle Λ f₂) (chartConeTriangleπ₁Iso Λ f₂) (chartConeTriangleπ₂Iso Λ f₂ h)
    (chartConeTriangle_mor₁ Λ f₂ h) (chartConeTriangle_distinguished Λ f₂)
    (chartConeTriangle Λ f₁) (chartConeTriangleπ₁Iso Λ f₁) (chartConeTriangleπ₂Iso Λ f₁ h)
    (chartConeTriangle_mor₁ Λ f₁ h) (chartConeTriangle_distinguished Λ f₁)
    _ _ (chartMapExchange Λ ι u hu) K

/-- The first component of the chart triangle map is the pullback comparison of the special
fibres. -/
theorem chartMapTriangle_hom₁ :
    (chartMapTriangle Λ ι u hu h K).hom₁ =
      (pullbackSquareComparison Λ (traitNearbyModelMap ι u hu).commSq_i).hom.app K :=
  FunctorialCone.mapExchangeTriangle_hom₁
    (catD := ModuleRingedComparison.compactInternalDerivedCategory Λ (strictChartSpecial ι f₂))
    (catD' := ModuleRingedComparison.compactInternalDerivedCategory Λ (strictChartSpecial ι f₁))
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ (chartMapExchange_hom₁ Λ ι u hu) K

/-- The second component of the chart triangle map is the pullback exchange of nearby cycles. -/
theorem chartMapTriangle_hom₂ :
    (chartMapTriangle Λ ι u hu h K).hom₂ = ((traitNearbyModelMap ι u hu).pullbackExchange Λ).app K :=
  FunctorialCone.mapExchangeTriangle_hom₂
    (catD := ModuleRingedComparison.compactInternalDerivedCategory Λ (strictChartSpecial ι f₂))
    (catD' := ModuleRingedComparison.compactInternalDerivedCategory Λ (strictChartSpecial ι f₁))
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ (chartMapExchange_hom₂ Λ ι u hu h) K

/-- The third component of the chart triangle map is that of the chart exchange. -/
theorem chartMapTriangle_hom₃ :
    (chartMapTriangle Λ ι u hu h K).hom₃ = ((chartMapExchange Λ ι u hu).app K).hom₃ :=
  FunctorialCone.mapExchangeTriangle_hom₃
    (catD := ModuleRingedComparison.compactInternalDerivedCategory Λ (strictChartSpecial ι f₂))
    (catD' := ModuleRingedComparison.compactInternalDerivedCategory Λ (strictChartSpecial ι f₁))
    _ _ _ _ _ _ _ _ _ _ _ _ _ K

set_option maxHeartbeats 1000000 in
/-- The third component of the chart triangle map is an isomorphism: both triangles are
distinguished, the pullback comparison is invertible, and the pullback exchange of nearby cycles
along a weakly étale map is invertible. -/
theorem isIso_chartMapTriangle_hom₃ : IsIso (chartMapTriangle Λ ι u hu h K).hom₃ := by
  have hm : IsIso ((traitNearbyModelMap ι u hu).pullbackExchange Λ) :=
    (traitNearbyModelMap ι u hu).isIso_pullbackExchange_of_weaklyEtale Λ
      (isPullback_traitNearbyGenericMap ι u hu).flip
  have h₁ : IsIso (chartMapTriangle Λ ι u hu h K).hom₁ := by
    rw [chartMapTriangle_hom₁]
    exact Iso.isIso_hom ((pullbackSquareComparison Λ (traitNearbyModelMap ι u hu).commSq_i).app K)
  have h₂ : IsIso (chartMapTriangle Λ ι u hu h K).hom₂ := by
    rw [chartMapTriangle_hom₂]
    exact NatIso.isIso_app_of_isIso _ K
  exact isIso₃_of_isIso₁₂ (chartMapTriangle Λ ι u hu h K)
    ((L((strictChartSpecialMap ι u hu)^*⟦Λ⟧)).map_distinguished _
      ((chartSpecializationCone Λ f₂ h).triangle_distinguished _))
    ((chartSpecializationCone Λ f₁ h).triangle_distinguished _) h₁ h₂

end Langlands.Henniart.Laumon
