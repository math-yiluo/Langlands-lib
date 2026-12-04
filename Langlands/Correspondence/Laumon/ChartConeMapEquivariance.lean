import Langlands.Correspondence.Laumon.ChartConeMapTriangle
import Langlands.Correspondence.Laumon.DerivedPullbackGaloisCoherence
import Langlands.Correspondence.Laumon.VanishingCyclesNaturalProperExchange

/-!
# Galois equivariance of the weakly étale exchange of specialization cones

For a weakly étale map `u : X₁ ⟶ X₂` over `Spec A` and a complex `B` on `X₂`, the third component
of the exchange `chartMapExchange` of the specialization cones at `B^nr`, followed by the cone map
of the identification `L(sT)^* B^nr ⟶ (Lu^* B)^nr`, intertwines the arithmetic actions
`chartAct` of the two strict charts (`chartMapExchange_hom₃_galois`). The proof factors the
exchange along the composite morphism of models in two ways — the Galois automorphism of
`X₁^nr` followed by the map of charts, and the map of charts followed by the Galois automorphism
of `X₂^nr` — by the composition law `genMapExchange_comp_hom₃`, and compares the identifications
of pullbacks of `B` by the coherence of the composition isomorphisms of derived pullbacks
(`compOfEq_input_galois`).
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

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]


section Equivariance

variable {k : Type u} [Field k] {A : Type u} [CommRing A] (ι : A →+* endStrictRing k)
  {X₁ X₂ : Scheme.{u}} {f₁ : X₁ ⟶ Spec (.of A)} {f₂ : X₂ ⟶ Spec (.of A)}
  (u : X₁ ⟶ X₂) (hu : u ≫ f₂ = f₁)

/-- The identification of the pullback along the map of strict charts of the strict pullback of
`B` with the strict pullback of `Lu^* B`. -/
def strictChartMapPullbackHom
    (B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X₂) Ab.{u + 1})
      (condensedRingObj Λ X₂))) :
    L((strictChartMap ι u hu)^*⟦Λ⟧).obj (strictChartPullback Λ ι f₂ B) ⟶
      strictChartPullback Λ ι f₁ (L((u)^*⟦Λ⟧).obj B) :=
  (leftDerivedUpperStarCompOfEq Λ (strictChartMap_projection ι u hu)).inv.app B ≫
    (leftDerivedUpperStarComp Λ (strictChartProjection ι f₁) u).hom.app B

variable [WeaklyEtale u] (σ : Gal(endGenericClosure k/endField k))
  (hσ : (strictRingGalois σ).comp ι = ι)

set_option maxHeartbeats 1000000 in
/-- **Galois equivariance of the weakly étale exchange of specialization cones.** The third
component of the chart exchange at `B^nr`, followed by the identification of
`L(sT)^* B^nr` with `(Lu^* B)^nr`, intertwines the pulled-back action of `σ` on the cone of
`B^nr` with the action of `σ` on the cone of `(Lu^* B)^nr`, through the pullback comparison of the
square of special fibres and Galois automorphisms. -/
theorem chartMapExchange_hom₃_galois (h : StrictTraitGenericPointsWeaklyEtaleStatement.{u})
    (B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X₂) Ab.{u + 1})
      (condensedRingObj Λ X₂))) :
    L((strictChartSpecialGalois f₁ σ hσ)^*⟦Λ⟧).map
        ((chartMapExchange Λ ι u hu).app (strictChartPullback Λ ι f₂ B)).hom₃ ≫
      L((strictChartSpecialGalois f₁ σ hσ)^*⟦Λ⟧).map
        ((chartConeTriangle Λ f₁).map (strictChartMapPullbackHom Λ ι u hu B)).hom₃ ≫
      (chartActTriangle Λ f₁ h (L((u)^*⟦Λ⟧).obj B) σ hσ).hom₃ =
    (pullbackSquareComparison Λ (strictChartSpecialGaloisSquare ι u hu σ hσ).flip).hom.app
        ((chartConeTriangle Λ f₂).obj (strictChartPullback Λ ι f₂ B)).obj₃ ≫
      L((strictChartSpecialMap ι u hu)^*⟦Λ⟧).map (chartActTriangle Λ f₂ h B σ hσ).hom₃ ≫
      ((chartMapExchange Λ ι u hu).app (strictChartPullback Λ ι f₂ B)).hom₃ ≫
      ((chartConeTriangle Λ f₁).map (strictChartMapPullbackHom Λ ι u hu B)).hom₃ := by
  have : MorphismProperty.ContainsIdentities (@WeaklyEtale : MorphismProperty Scheme.{u}) :=
    MorphismProperty.IsMultiplicative.toContainsIdentities
  have : WeaklyEtale (traitNearbyModelGalois f₁ σ hσ).total :=
    MorphismProperty.of_isIso @WeaklyEtale _
  have : WeaklyEtale (traitNearbyModelGalois f₂ σ hσ).total :=
    MorphismProperty.of_isIso @WeaklyEtale _
  have sqli := (traitNearbyModelGalois f₁ σ hσ).commSq_i.vert_comp
    (traitNearbyModelMap ι u hu).commSq_i
  have sqlj := (traitNearbyModelGalois f₁ σ hσ).commSq_j.horiz_comp
    (traitNearbyModelMap ι u hu).commSq_j
  have eT : (traitNearbyModelMap ι u hu).total ≫ (traitNearbyModelGalois f₂ σ hσ).total =
      (traitNearbyModelGalois f₁ σ hσ).total ≫ (traitNearbyModelMap ι u hu).total :=
    (strictChartGalois_comp_strictChartMap ι u hu σ hσ).symm
  have eS := (strictChartSpecialGaloisSquare ι u hu σ hσ).w.symm
  have eG : (traitNearbyModelMap ι u hu).generic ≫ (traitNearbyModelGalois f₂ σ hσ).generic =
      (traitNearbyModelGalois f₁ σ hσ).generic ≫ (traitNearbyModelMap ι u hu).generic :=
    (traitNearbyGenericGalois_comp_traitNearbyGenericMap ι u hu σ hσ).symm
  -- the two factorizations of the composite exchange
  have hB := genMapExchange_comp_hom₃ Λ (traitNearbyModel ι f₂).i (traitNearbyModel ι f₂).j
    (traitNearbyModel ι f₁).i (traitNearbyModel ι f₁).j
    (traitNearbyModel ι f₁).i (traitNearbyModel ι f₁).j
    (traitNearbyModelMap ι u hu).commSq_i (traitNearbyModelMap ι u hu).commSq_j
    (traitNearbyModelGalois f₁ σ hσ).commSq_i (traitNearbyModelGalois f₁ σ hσ).commSq_j
    sqli sqlj rfl rfl rfl (strictChartPullback Λ ι f₂ B)
  have hA := genMapExchange_comp_hom₃ Λ (traitNearbyModel ι f₂).i (traitNearbyModel ι f₂).j
    (traitNearbyModel ι f₂).i (traitNearbyModel ι f₂).j
    (traitNearbyModel ι f₁).i (traitNearbyModel ι f₁).j
    (traitNearbyModelGalois f₂ σ hσ).commSq_i (traitNearbyModelGalois f₂ σ hσ).commSq_j
    (traitNearbyModelMap ι u hu).commSq_i (traitNearbyModelMap ι u hu).commSq_j
    sqli sqlj eT eS eG (strictChartPullback Λ ι f₂ B)
  rw [chartActTriangle_hom₃_eq_galoisExchange Λ f₁ σ hσ h,
    chartActTriangle_hom₃_eq_galoisExchange Λ f₂ σ hσ h]
  -- naturality of the Galois exchange of the local chart in the identification of pullbacks
  have nat₁ : L((strictChartSpecialGalois f₁ σ hσ)^*⟦Λ⟧).map
        ((chartConeTriangle Λ f₁).map (strictChartMapPullbackHom Λ ι u hu B)).hom₃ ≫
      ((chartGaloisExchange Λ f₁ σ hσ).app (strictChartPullback Λ ι f₁ (L((u)^*⟦Λ⟧).obj B))).hom₃ =
      ((chartGaloisExchange Λ f₁ σ hσ).app
          (L((strictChartMap ι u hu)^*⟦Λ⟧).obj (strictChartPullback Λ ι f₂ B))).hom₃ ≫
        ((chartConeTriangle Λ f₁).map (L((strictChartGalois f₁ σ hσ)^*⟦Λ⟧).map
          (strictChartMapPullbackHom Λ ι u hu B))).hom₃ :=
    congrArg TriangleMorphism.hom₃
      ((chartGaloisExchange Λ f₁ σ hσ).naturality (strictChartMapPullbackHom Λ ι u hu B))
  -- naturality of the chart exchange in the identification `L(g₂)^* B^nr ⟶ B^nr`
  have nat₂ : L((strictChartSpecialMap ι u hu)^*⟦Λ⟧).map
        ((chartConeTriangle Λ f₂).map ((leftDerivedUpperStarCompOfEq Λ
          (strictChartGalois_projection (f := f₂) σ hσ)).inv.app B)).hom₃ ≫
      ((chartMapExchange Λ ι u hu).app (strictChartPullback Λ ι f₂ B)).hom₃ =
      ((chartMapExchange Λ ι u hu).app
          (L((strictChartGalois f₂ σ hσ)^*⟦Λ⟧).obj (strictChartPullback Λ ι f₂ B))).hom₃ ≫
        ((chartConeTriangle Λ f₁).map (L((strictChartMap ι u hu)^*⟦Λ⟧).map
          ((leftDerivedUpperStarCompOfEq Λ
            (strictChartGalois_projection (f := f₂) σ hσ)).inv.app B))).hom₃ :=
    congrArg TriangleMorphism.hom₃ ((chartMapExchange Λ ι u hu).naturality
      ((leftDerivedUpperStarCompOfEq Λ (strictChartGalois_projection (f := f₂) σ hσ)).inv.app B))
  -- coherence of the identifications of pullbacks of `B`
  have hII := compOfEq_input_galois Λ (g₁ := strictChartGalois f₁ σ hσ) (s := strictChartMap ι u hu)
    (g₂ := strictChartGalois f₂ σ hσ) (p₁ := strictChartProjection ι f₁)
    (p₂ := strictChartProjection ι f₂) (v := u) rfl
    (strictChartGalois_comp_strictChartMap ι u hu σ hσ).symm
    (strictChartGalois_projection (f := f₁) σ hσ) (strictChartGalois_projection (f := f₂) σ hσ)
    (strictChartMap_projection ι u hu) B
  have htail : ((chartConeTriangle Λ f₁).map ((leftDerivedUpperStarCompOfEq Λ
        (rfl : strictChartGalois f₁ σ hσ ≫ strictChartMap ι u hu =
          strictChartGalois f₁ σ hσ ≫ strictChartMap ι u hu)).hom.app
          (strictChartPullback Λ ι f₂ B))).hom₃ ≫
      ((chartConeTriangle Λ f₁).map (L((strictChartGalois f₁ σ hσ)^*⟦Λ⟧).map
          (strictChartMapPullbackHom Λ ι u hu B))).hom₃ ≫
      ((chartConeTriangle Λ f₁).map ((leftDerivedUpperStarCompOfEq Λ
          (strictChartGalois_projection (f := f₁) σ hσ)).inv.app (L((u)^*⟦Λ⟧).obj B))).hom₃ =
      ((chartConeTriangle Λ f₁).map ((leftDerivedUpperStarCompOfEq Λ eT).hom.app
          (strictChartPullback Λ ι f₂ B))).hom₃ ≫
      ((chartConeTriangle Λ f₁).map (L((strictChartMap ι u hu)^*⟦Λ⟧).map
          ((leftDerivedUpperStarCompOfEq Λ
            (strictChartGalois_projection (f := f₂) σ hσ)).inv.app B))).hom₃ ≫
      ((chartConeTriangle Λ f₁).map (strictChartMapPullbackHom Λ ι u hu B)).hom₃ := by
    have hcore := (congrArg (((leftDerivedUpperStarCompOfEq Λ
        (rfl : strictChartGalois f₁ σ hσ ≫ strictChartMap ι u hu =
          strictChartGalois f₁ σ hσ ≫ strictChartMap ι u hu)).hom.app
          (strictChartPullback Λ ι f₂ B)) ≫ ·)
      ((eq_whisker ((L((strictChartGalois f₁ σ hσ)^*⟦Λ⟧)).map_comp
          ((leftDerivedUpperStarCompOfEq Λ (strictChartMap_projection ι u hu)).inv.app B)
          ((leftDerivedUpperStarComp Λ (strictChartProjection ι f₁) u).hom.app B))
        ((leftDerivedUpperStarCompOfEq Λ
          (strictChartGalois_projection (f := f₁) σ hσ)).inv.app (L((u)^*⟦Λ⟧).obj B))).trans
        (Category.assoc _ _ _))).trans hII
    exact (congrArg (_ ≫ ·) (triangle_map_comp_hom₃ _ _ _)).trans
      ((triangle_map_comp_hom₃ _ _ _).trans
        ((congrArg (fun x => ((chartConeTriangle Λ f₁).map x).hom₃) hcore).trans
          ((triangle_map_comp_hom₃ _ _ _).symm.trans
            (congrArg (_ ≫ ·) (triangle_map_comp_hom₃ _ _ _).symm))))
  have h0 := pullbackSquareComparison_hom_app_comp_compOfEq_inv Λ
    (strictChartSpecialGaloisSquare ι u hu σ hσ).flip eS
    ((chartConeTriangle Λ f₂).obj (strictChartPullback Λ ι f₂ B)).obj₃
  exact action_chase
    ((leftDerivedUpperStarComp Λ (strictChartSpecialGalois f₁ σ hσ)
      (strictChartSpecialMap ι u hu)).app
        ((chartConeTriangle Λ f₂).obj (strictChartPullback Λ ι f₂ B)).obj₃)
    ((leftDerivedUpperStarCompOfEq Λ eS).app
        ((chartConeTriangle Λ f₂).obj (strictChartPullback Λ ι f₂ B)).obj₃)
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hB hA nat₁ nat₂ htail h0
    ((L((strictChartSpecialMap ι u hu)^*⟦Λ⟧)).map_comp _ _)

end Equivariance

end Langlands.Henniart.Laumon
