import Langlands.Correspondence.Laumon.ChartConeAction
import Langlands.Correspondence.Laumon.WeaklyEtaleChartNearbyStalk
import Langlands.CategoryTheory.DerivedFactorRealizationTwo
import Langlands.CategoryTheory.UnitExchangePasting
import Langlands.Correspondence.Laumon.ChartConeActionLaws
import Langlands.Correspondence.Laumon.StrictChartFibreSquares
import WeilConjectures.SixFunctors.NearbyCycles.OpenExchange

/-!
# Cone exchanges along morphisms of specialization squares

For a specialization square `i : S ⟶ T`, `j : G ⟶ T`, the derived cone triangle of the unit of
`j^* ⊣ j_*` followed by `i^*` (`genUnit`) is computed on K-injective representatives: its first
two vertices are the right derived functors of `i^*` and of `i^* ∘ j_* ∘ j^*`, and its third vertex
is `Φ'(K)`. The first vertex is `Li^* K` (`unitConeπ₁Iso`); when `j^*` preserves K-injective
complexes, for instance when `j` is weakly étale, the second vertex is `Li^* Rj_* Lj^* K`
(`unitConeπ₂Iso`). `genExchange` (module
`Langlands.Correspondence.Laumon.ChartConeAction`) exchanges these triangles with the pullback
along an automorphism of one square. This module exchanges them along a morphism between two
squares whose map of total spaces is weakly étale (`genMapExchange`), identifies its first two
components with the pullback comparison and the derived exchange of the units, proves the
composition law for composable morphisms of squares, and specializes the construction to the map
of strict charts induced by a weakly étale map of charts (`chartMapExchange`), whose second
component is the pullback exchange of nearby cycles of the morphism of models
`traitNearbyModelMap`.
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


section TwoSquares

variable {T₁ S₁ G₁ T₂ S₂ G₂ : Scheme.{u}} (i₁ : S₁ ⟶ T₁) (j₁ : G₁ ⟶ T₁) (i₂ : S₂ ⟶ T₂)
  (j₂ : G₂ ⟶ T₂) {fT : T₂ ⟶ T₁} {fS : S₂ ⟶ S₁} {fG : G₂ ⟶ G₁} [WeaklyEtale fT]
  (sqi : CommSq i₂ fS fT i₁) (sqj : CommSq fG j₂ j₁ fT)

/-- The exchange of the cone triangles of `genUnit` along a morphism of specialization squares. -/
def genMapExchange :
    derivedConeTriangle (genUnit Λ i₁ j₁) ⋙ L((fS)^*⟦Λ⟧).mapTriangle ⟶
      L((fT)^*⟦Λ⟧) ⋙ derivedConeTriangle (genUnit Λ i₂ j₂) :=
  derivedConeTriangleExchange (genUnit Λ i₁ j₁) (genUnit Λ i₂ j₂) ((fT)^*⟦Λ⟧) ((fS)^*⟦Λ⟧)
    (upperStarSquareComparison Λ sqi).hom
    (unitExchangeSnd (upperStarLowerStarAdjunction Λ j₁) (upperStarLowerStarAdjunction Λ j₂)
      (upperStarSquareComparison Λ sqi).hom (upperStarSquareComparison Λ sqj))
    (unitExchange_comm _ _ _ _) (upperStarQIso Λ fT) (upperStarQIso Λ fS)

/-- The first component of the exchange is the pullback comparison of the `i`-square. -/
theorem genMapExchange_hom₁
    (K : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology T₁) Ab.{u + 1})
      (condensedRingObj Λ T₁))) :
    L((fS)^*⟦Λ⟧).map ((unitConeπ₁Iso (upperStarLowerStarAdjunction Λ j₁)
        (asIso ((i₁)^*⟦Λ⟧).leftDerivedFunctorCounit)).inv.app K) ≫
        ((genMapExchange Λ i₁ j₁ i₂ j₂ sqi sqj).app K).hom₁ ≫
        (unitConeπ₁Iso (upperStarLowerStarAdjunction Λ j₂)
          (asIso ((i₂)^*⟦Λ⟧).leftDerivedFunctorCounit)).hom.app (L((fT)^*⟦Λ⟧).obj K) =
      (pullbackSquareComparison Λ sqi).hom.app K :=
  unitConeExchange_hom₁ (upperStarLowerStarAdjunction Λ j₁) (upperStarLowerStarAdjunction Λ j₂)
    (upperStarSquareComparison Λ sqi).hom (upperStarSquareComparison Λ sqj)
    (asIso ((i₁)^*⟦Λ⟧).leftDerivedFunctorCounit) (asIso ((i₂)^*⟦Λ⟧).leftDerivedFunctorCounit)
    (upperStarQIso Λ fT) (upperStarQIso Λ fS) (pullbackSquareComparison Λ sqi).hom
    (fstRealization_of_factorIso₂ (upperStarComp Λ fS i₁) (upperStarComp Λ i₂ fT)
      (by rw [sqi.w]) (pullbackSquareComparison Λ sqi).hom rfl
      (upperStarSquareComparison Λ sqi).hom rfl) K

variable [WeaklyEtale j₁] [WeaklyEtale j₂] [WeaklyEtale fG]

set_option maxHeartbeats 1000000 in
/-- The second component of the exchange is the derived exchange of the targets of the units,
built from the pullback comparisons of the `i`- and `j`-squares. -/
theorem genMapExchange_hom₂
    (K : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology T₁) Ab.{u + 1})
      (condensedRingObj Λ T₁))) :
    L((fS)^*⟦Λ⟧).map ((unitConeπ₂Iso (upperStarLowerStarAdjunction Λ j₁)
        (asIso ((i₁)^*⟦Λ⟧).leftDerivedFunctorCounit)
        (asIso ((j₁)^*⟦Λ⟧).leftDerivedFunctorCounit)).inv.app K) ≫
        ((genMapExchange Λ i₁ j₁ i₂ j₂ sqi sqj).app K).hom₂ ≫
        (unitConeπ₂Iso (upperStarLowerStarAdjunction Λ j₂)
          (asIso ((i₂)^*⟦Λ⟧).leftDerivedFunctorCounit)
          (asIso ((j₂)^*⟦Λ⟧).leftDerivedFunctorCounit)).hom.app (L((fT)^*⟦Λ⟧).obj K) =
      (derivedUnitExchangeSnd (Adjunction.derivedAdjunction (upperStarLowerStarAdjunction Λ j₁))
        (Adjunction.derivedAdjunction (upperStarLowerStarAdjunction Λ j₂))
        (pullbackSquareComparison Λ sqi).hom
        (pullbackSquareComparison Λ sqj)).app K :=
  unitConeExchange_hom₂ (upperStarLowerStarAdjunction Λ j₁) (upperStarLowerStarAdjunction Λ j₂)
    (upperStarSquareComparison Λ sqi).hom (upperStarSquareComparison Λ sqj)
    (asIso ((i₁)^*⟦Λ⟧).leftDerivedFunctorCounit) (asIso ((i₂)^*⟦Λ⟧).leftDerivedFunctorCounit)
    (upperStarQIso Λ fT) (upperStarQIso Λ fS)
    (asIso ((j₁)^*⟦Λ⟧).leftDerivedFunctorCounit) (asIso ((j₂)^*⟦Λ⟧).leftDerivedFunctorCounit)
    (Adjunction.derivedAdjunction (upperStarLowerStarAdjunction Λ j₁))
    (Adjunction.derivedAdjunction (upperStarLowerStarAdjunction Λ j₂))
    (upperStarQIso Λ fG) (pullbackSquareComparison Λ sqi).hom (pullbackSquareComparison Λ sqj)
    (fstRealization_of_factorIso₂ (upperStarComp Λ fS i₁) (upperStarComp Λ i₂ fT)
      (by rw [sqi.w]) (pullbackSquareComparison Λ sqi).hom rfl
      (upperStarSquareComparison Λ sqi).hom rfl)
    (jRealization_of_factorIso₂ (upperStarComp Λ j₂ fT) (upperStarComp Λ fG j₁)
      (by rw [sqj.w]) (pullbackSquareComparison Λ sqj).hom rfl
      (upperStarSquareComparison Λ sqj).hom rfl)
    (unitCompat_derivedAdjunction (upperStarLowerStarAdjunction Λ j₂))
    (counitCompat_derivedAdjunction (upperStarLowerStarAdjunction Λ j₁)) K

end TwoSquares

section ThreeSquares

variable {T₀ S₀ G₀ T₁ S₁ G₁ T₂ S₂ G₂ : Scheme.{u}} (i₀ : S₀ ⟶ T₀) (j₀ : G₀ ⟶ T₀)
  (i₁ : S₁ ⟶ T₁) (j₁ : G₁ ⟶ T₁) (i₂ : S₂ ⟶ T₂) (j₂ : G₂ ⟶ T₂)
  {hT : T₁ ⟶ T₀} {hS : S₁ ⟶ S₀} {hG : G₁ ⟶ G₀} {kT : T₂ ⟶ T₁} {kS : S₂ ⟶ S₁} {kG : G₂ ⟶ G₁}
  {lT : T₂ ⟶ T₀} {lS : S₂ ⟶ S₀} {lG : G₂ ⟶ G₀}

/-- Vertical pasting of the pullback comparisons of the squares `i₁ ≫ hT = hS ≫ i₀` and
`i₂ ≫ kT = kS ≫ i₁`. -/
theorem upperStarSquareComparison_paste_vert₂ (sqh : CommSq i₁ hS hT i₀)
    (sqk : CommSq i₂ kS kT i₁) (sql : CommSq i₂ (kS ≫ hS) (kT ≫ hT) i₀)
    (N : CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology T₀) Ab.{u + 1}) (condensedRingObj Λ T₀)) :
    (upperStarSquareComparison Λ sql).hom.app N ≫
        (i₂)^*⟦Λ⟧.map ((upperStarComp Λ kT hT).hom.app N) =
      (upperStarComp Λ kS hS).hom.app ((i₀)^*⟦Λ⟧.obj N) ≫
        (kS)^*⟦Λ⟧.map ((upperStarSquareComparison Λ sqh).hom.app N) ≫
        (upperStarSquareComparison Λ sqk).hom.app ((hT)^*⟦Λ⟧.obj N) := by
  have hW : (i₂)^*⟦Λ⟧.map ((upperStarComp Λ kT hT).hom.app N) ≫
      (upperStarSquareComparison Λ sqk.flip).hom.app ((hT)^*⟦Λ⟧.obj N) ≫
        (kS)^*⟦Λ⟧.map ((upperStarSquareComparison Λ sqh.flip).hom.app N) =
      (upperStarSquareComparison Λ sql.flip).hom.app N ≫
        (upperStarComp Λ kS hS).hom.app ((i₀)^*⟦Λ⟧.obj N) :=
    upperStarSquareComparison_paste Λ sqh.flip sqk.flip sql.flip N
  rw [upperStarSquareComparison_flip_hom Λ sqh, upperStarSquareComparison_flip_hom Λ sqk,
    upperStarSquareComparison_flip_hom Λ sql] at hW
  have e₂ : (kS)^*⟦Λ⟧.map ((upperStarSquareComparison Λ sqh).inv.app N) ≫
      (kS)^*⟦Λ⟧.map ((upperStarSquareComparison Λ sqh).hom.app N) = 𝟙 _ := by
    rw [← Functor.map_comp, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id]
  rw [← cancel_epi ((upperStarSquareComparison Λ sql).inv.app N), Iso.inv_hom_id_app_assoc,
    ← reassoc_of% hW, reassoc_of% e₂, Iso.inv_hom_id_app]
  exact (Category.comp_id _).symm

variable [WeaklyEtale hT] [WeaklyEtale kT] [WeaklyEtale lT]
  (sqhi : CommSq i₁ hS hT i₀) (sqhj : CommSq hG j₁ j₀ hT)
  (sqki : CommSq i₂ kS kT i₁) (sqkj : CommSq kG j₂ j₁ kT)
  (sqli : CommSq i₂ lS lT i₀) (sqlj : CommSq lG j₂ j₀ lT)

set_option maxHeartbeats 1000000 in
/-- **Composition law of the exchanges of the cone triangles along morphisms of specialization
squares**, third component: for `kT ≫ hT = lT`, `kS ≫ hS = lS` and `kG ≫ hG = lG`, the exchange
along the composite is the composite of the exchanges, through the composition isomorphisms of
the derived pullbacks. -/
theorem genMapExchange_comp_hom₃ (eT : kT ≫ hT = lT) (eS : kS ≫ hS = lS) (eG : kG ≫ hG = lG)
    (K : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology T₀) Ab.{u + 1})
      (condensedRingObj Λ T₀))) :
    ((genMapExchange Λ i₀ j₀ i₂ j₂ sqli sqlj).app K).hom₃ ≫
        ((derivedConeTriangle (genUnit Λ i₂ j₂)).map
          ((leftDerivedUpperStarCompOfEq Λ eT).hom.app K)).hom₃ =
      (leftDerivedUpperStarCompOfEq Λ eS).hom.app
          ((derivedConeTriangle (genUnit Λ i₀ j₀)).obj K).obj₃ ≫
        L((kS)^*⟦Λ⟧).map ((genMapExchange Λ i₀ j₀ i₁ j₁ sqhi sqhj).app K).hom₃ ≫
        ((genMapExchange Λ i₁ j₁ i₂ j₂ sqki sqkj).app (L((hT)^*⟦Λ⟧).obj K)).hom₃ := by
  subst eT eS eG
  have ha := upperStarSquareComparison_paste_vert₂ Λ i₀ i₁ i₂ sqhi sqki sqli
  have hc : ∀ M, (upperStarSquareComparison Λ sqlj).hom.app M ≫
      (upperStarComp Λ kG hG).hom.app ((j₀)^*⟦Λ⟧.obj M) =
      (j₂)^*⟦Λ⟧.map ((upperStarComp Λ kT hT).hom.app M) ≫
        (upperStarSquareComparison Λ sqkj).hom.app ((hT)^*⟦Λ⟧.obj M) ≫
        (kG)^*⟦Λ⟧.map ((upperStarSquareComparison Λ sqhj).hom.app M) :=
    fun M => (upperStarSquareComparison_paste Λ sqhj sqkj sqlj M).symm
  have hb := unitExchangeSnd_paste_along (upperStarLowerStarAdjunction Λ j₀)
    (upperStarLowerStarAdjunction Λ j₁) (upperStarLowerStarAdjunction Λ j₂)
    (upperStarSquareComparison Λ sqki).hom (upperStarSquareComparison Λ sqhi).hom
    (upperStarSquareComparison Λ sqli).hom (upperStarSquareComparison Λ sqkj)
    (upperStarSquareComparison Λ sqhj) (upperStarSquareComparison Λ sqlj)
    (upperStarComp Λ kT hT).hom (upperStarComp Λ kS hS).hom (upperStarComp Λ kG hG).hom
    ha hc
  exact derivedConeTriangleExchange_comp_hom₃ (genUnit Λ i₀ j₀) (genUnit Λ i₁ j₁) (genUnit Λ i₂ j₂)
    ((hT)^*⟦Λ⟧) ((hS)^*⟦Λ⟧) (upperStarSquareComparison Λ sqhi).hom
    (unitExchangeSnd (upperStarLowerStarAdjunction Λ j₀) (upperStarLowerStarAdjunction Λ j₁)
      (upperStarSquareComparison Λ sqhi).hom (upperStarSquareComparison Λ sqhj))
    (unitExchange_comm _ _ _ _)
    ((kT)^*⟦Λ⟧) ((kS)^*⟦Λ⟧) (upperStarSquareComparison Λ sqki).hom
    (unitExchangeSnd (upperStarLowerStarAdjunction Λ j₁) (upperStarLowerStarAdjunction Λ j₂)
      (upperStarSquareComparison Λ sqki).hom (upperStarSquareComparison Λ sqkj))
    (unitExchange_comm _ _ _ _)
    ((kT ≫ hT)^*⟦Λ⟧) ((kS ≫ hS)^*⟦Λ⟧) (upperStarSquareComparison Λ sqli).hom
    (unitExchangeSnd (upperStarLowerStarAdjunction Λ j₀) (upperStarLowerStarAdjunction Λ j₂)
      (upperStarSquareComparison Λ sqli).hom (upperStarSquareComparison Λ sqlj))
    (unitExchange_comm _ _ _ _)
    (upperStarComp Λ kT hT).hom (upperStarComp Λ kS hS).hom
    (upperStarQIso Λ hT) (upperStarQIso Λ hS) (upperStarQIso Λ kT) (upperStarQIso Λ kS)
    (upperStarQIso Λ (kT ≫ hT)) (upperStarQIso Λ (kS ≫ hS))
    (leftDerivedUpperStarComp Λ kT hT).hom (leftDerivedUpperStarComp Λ kS hS).hom
    ha hb
    (fun K => leftDerivedUpperStarComp_hom_app_Q Λ kT hT K)
    (fun K => leftDerivedUpperStarComp_hom_app_Q Λ kS hS K) K

end ThreeSquares

section ChartMaps

variable {k : Type u} [Field k] {A : Type u} [CommRing A] (ι : A →+* endStrictRing k)
  {X₁ X₂ : Scheme.{u}} {f₁ : X₁ ⟶ Spec (.of A)} {f₂ : X₂ ⟶ Spec (.of A)}
  (u : X₁ ⟶ X₂) (hu : u ≫ f₂ = f₁)

/-- The map of geometric generic fibres induced by a weakly étale map over `Spec A` is weakly
étale. -/
theorem weaklyEtale_traitNearbyGenericMap [WeaklyEtale u] :
    WeaklyEtale (traitNearbyGenericMap ι u hu) :=
  haveI := weaklyEtale_strictChartMap ι u hu
  MorphismProperty.of_isPullback (P := @WeaklyEtale) (isPullback_traitNearbyGenericMap ι u hu)
    inferInstance

/-- The pullback exchange of the morphism of chart models induced by `u` is the derived exchange
of the targets of the units, built from the pullback comparisons of its squares. -/
theorem traitMapPullbackExchange_eq :
    (traitNearbyModelMap ι u hu).pullbackExchange Λ =
      derivedUnitExchangeSnd
        (Adjunction.derivedAdjunction (upperStarLowerStarAdjunction Λ (traitNearbyModel ι f₂).j))
        (Adjunction.derivedAdjunction (upperStarLowerStarAdjunction Λ (traitNearbyModel ι f₁).j))
        (pullbackSquareComparison Λ (traitNearbyModelMap ι u hu).commSq_i).hom
        (pullbackSquareComparison Λ (traitNearbyModelMap ι u hu).commSq_j) := by
  have e : pullbackSquareComparison Λ (traitNearbyModelMap ι u hu).commSq_ε =
      (pullbackSquareComparison Λ (traitNearbyModelMap ι u hu).commSq_j).symm :=
    pullbackSquareComparison_flip Λ (traitNearbyModelMap ι u hu).commSq_j
  unfold NearbyCyclesModel.Hom.pullbackExchange
  rw [e]
  rfl

variable [WeaklyEtale u]

/-- The total map of the morphism of chart models induced by a weakly étale `u` is weakly
étale. -/
instance weaklyEtale_traitNearbyModelMap_total : WeaklyEtale (traitNearbyModelMap ι u hu).total :=
  weaklyEtale_strictChartMap ι u hu

/-- The generic map of the morphism of chart models induced by a weakly étale `u` is weakly
étale. -/
instance weaklyEtale_traitNearbyModelMap_generic :
    WeaklyEtale (traitNearbyModelMap ι u hu).generic :=
  weaklyEtale_traitNearbyGenericMap ι u hu

/-- The exchange of the cone triangles of specialization along the map of strict charts induced
by a weakly étale map `u` over `Spec A`. -/
def chartMapExchange :
    chartConeTriangle Λ f₂ ⋙ L((strictChartSpecialMap ι u hu)^*⟦Λ⟧).mapTriangle ⟶
      L((strictChartMap ι u hu)^*⟦Λ⟧) ⋙ chartConeTriangle Λ f₁ :=
  haveI : @WeaklyEtale (traitNearbyModel ι f₁).total (traitNearbyModel ι f₂).total
      (strictChartMap ι u hu) := weaklyEtale_strictChartMap ι u hu
  genMapExchange Λ (traitNearbyModel ι f₂).i (traitNearbyModel ι f₂).j
    (traitNearbyModel ι f₁).i (traitNearbyModel ι f₁).j
    (traitNearbyModelMap ι u hu).commSq_i (traitNearbyModelMap ι u hu).commSq_j

/-- The first component of the chart exchange is the pullback comparison of the special
fibres. -/
theorem chartMapExchange_hom₁
    (K : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (traitNearbyModel ι f₂).total) Ab.{u + 1})
      (condensedRingObj Λ (traitNearbyModel ι f₂).total))) :
    L((strictChartSpecialMap ι u hu)^*⟦Λ⟧).map ((chartConeTriangleπ₁Iso Λ f₂).inv.app K) ≫
        ((chartMapExchange Λ ι u hu).app K).hom₁ ≫
        (chartConeTriangleπ₁Iso Λ f₁).hom.app (L((strictChartMap ι u hu)^*⟦Λ⟧).obj K) =
      (pullbackSquareComparison Λ (traitNearbyModelMap ι u hu).commSq_i).hom.app K :=
  genMapExchange_hom₁ Λ (traitNearbyModel ι f₂).i (traitNearbyModel ι f₂).j
    (traitNearbyModel ι f₁).i (traitNearbyModel ι f₁).j
    (traitNearbyModelMap ι u hu).commSq_i (traitNearbyModelMap ι u hu).commSq_j K

set_option maxHeartbeats 1000000 in
/-- The second component of the chart exchange is the pullback exchange of nearby cycles. -/
theorem chartMapExchange_hom₂ (h : StrictTraitGenericPointsWeaklyEtaleStatement.{u})
    (K : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (traitNearbyModel ι f₂).total) Ab.{u + 1})
      (condensedRingObj Λ (traitNearbyModel ι f₂).total))) :
    L((strictChartSpecialMap ι u hu)^*⟦Λ⟧).map ((chartConeTriangleπ₂Iso Λ f₂ h).inv.app K) ≫
        ((chartMapExchange Λ ι u hu).app K).hom₂ ≫
        (chartConeTriangleπ₂Iso Λ f₁ h).hom.app (L((strictChartMap ι u hu)^*⟦Λ⟧).obj K) =
      ((traitNearbyModelMap ι u hu).pullbackExchange Λ).app K := by
  have := weaklyEtale_traitNearbyModel_j h ι f₁
  have := weaklyEtale_traitNearbyModel_j h ι f₂
  have e := genMapExchange_hom₂ Λ (traitNearbyModel ι f₂).i (traitNearbyModel ι f₂).j
    (traitNearbyModel ι f₁).i (traitNearbyModel ι f₁).j
    (traitNearbyModelMap ι u hu).commSq_i (traitNearbyModelMap ι u hu).commSq_j K
  rw [traitMapPullbackExchange_eq Λ ι u hu]
  exact e

end ChartMaps

section Galois

variable {k : Type u} [Field k] {A : Type u} [CommRing A] {ι : A →+* endStrictRing k}
  {X : Scheme.{u}} (f : X ⟶ Spec (.of A)) (σ : Gal(endGenericClosure k/endField k))
  (hσ : (strictRingGalois σ).comp ι = ι)

/-- The exchange of the specialization-cone triangles along the Galois automorphism of a strict
chart, in the category structure of the functorial cones. -/
def chartGaloisExchange :
    chartConeTriangle Λ f ⋙ L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧).mapTriangle ⟶
      L((strictChartGalois f σ hσ)^*⟦Λ⟧) ⋙ chartConeTriangle Λ f :=
  haveI : MorphismProperty.ContainsIdentities (@WeaklyEtale : MorphismProperty Scheme.{u}) :=
    MorphismProperty.IsMultiplicative.toContainsIdentities
  haveI : @WeaklyEtale (traitNearbyModel ι f).total (traitNearbyModel ι f).total
      (strictChartGalois f σ hσ) :=
    haveI := isIso_strictChartGalois (f := f) σ hσ
    MorphismProperty.of_isIso @WeaklyEtale (strictChartGalois f σ hσ)
  genMapExchange Λ (traitNearbyModel ι f).i (traitNearbyModel ι f).j
    (traitNearbyModel ι f).i (traitNearbyModel ι f).j
    (traitNearbyModelGalois f σ hσ).commSq_i (traitNearbyModelGalois f σ hσ).commSq_j

/-- The third component of the action triangle of the specialization cone is the third component
of `chartGaloisExchange` followed by the cone map of `L(g_σ)^* B^nr ⟶ B^nr`. -/
theorem chartActTriangle_hom₃_eq_galoisExchange
    (h : StrictTraitGenericPointsWeaklyEtaleStatement.{u})
    (B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj Λ X))) :
    (chartActTriangle Λ f h B σ hσ).hom₃ =
      ((chartGaloisExchange Λ f σ hσ).app (strictChartPullback Λ ι f B)).hom₃ ≫
        ((chartConeTriangle Λ f).map ((leftDerivedUpperStarCompOfEq Λ
          (strictChartGalois_projection (f := f) σ hσ)).inv.app B)).hom₃ :=
  (chartActTriangle_hom₃ Λ f h B σ hσ).trans rfl

end Galois

end Langlands.Henniart.Laumon
