import Langlands.Correspondence.Laumon.ChartConeChange
import Langlands.Correspondence.Laumon.ChartConeActionLaws
import Langlands.Correspondence.Laumon.StrictTraitBaseChangeSpecialization
import Langlands.Correspondence.Laumon.VanishingCyclesMapsReduction
import Langlands.CategoryTheory.FunctorialConeExchangeChange

/-!
# The specialization cones under strict chart base change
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

open private specialInputComparison inputComparison nearbyInputComparison
  from Langlands.Correspondence.Laumon.StrictTraitBaseChange

section General

variable {k : Type u} [Field k] {A₀ A₁ : Type u} [CommRing A₀] [CommRing A₁] (r : A₀ →+* A₁)
  {X : Scheme.{u}} (f : X ⟶ Spec (.of A₀)) (ι₀ : A₀ →+* endStrictRing k)
  (ι₁ : A₁ →+* endStrictRing k) (h : ι₁.comp r = ι₀)
  (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]

instance isIso_strictChartBaseChangeModelHom_total :
    IsIso (strictChartBaseChangeModelHom r f ι₀ ι₁ h).total :=
  inferInstanceAs (IsIso (strictChartBaseChangeIso r f ι₀ ι₁ h).hom)

/-- The map of geometric generic fibres of the two strict charts is an isomorphism. -/
theorem isIso_strictChartBaseChangeGeneric : IsIso (strictChartBaseChangeGeneric r f ι₀ ι₁ h) := by
  have : IsIso (strictChartBaseChangeStrictGeneric r f ι₀ ι₁ h) := by
    unfold strictChartBaseChangeStrictGeneric
    infer_instance
  unfold strictChartBaseChangeGeneric
  infer_instance

/-- The exchange of the cone triangles of specialization of the two strict charts along the
identification of the nearby-cycles models `strictChartBaseChangeModelHom`. -/
def strictChartBaseChangeExchange :
    chartConeTriangle Λ (ι := ι₀) f ⋙
        L((strictChartBaseChangeSpecial r f ι₀ ι₁ h)^*⟦Λ⟧).mapTriangle ⟶
      L(((strictChartBaseChangeModelHom r f ι₀ ι₁ h).total)^*⟦Λ⟧) ⋙
        chartConeTriangle Λ (ι := ι₁) (chartBaseChangeMap r f) :=
  chartChangeExchange Λ (traitNearbyModel ι₀ f).i (traitNearbyModel ι₀ f).j
    (traitNearbyModel ι₁ (chartBaseChangeMap r f)).i (traitNearbyModel ι₁ (chartBaseChangeMap r f)).j
    (strictChartBaseChangeModelHom r f ι₀ ι₁ h).commSq_i
    (strictChartBaseChangeModelHom r f ι₀ ι₁ h).commSq_j

/-- The pullback exchange of the identification of the nearby-cycles models is the derived
exchange of the targets of the units, built from the pullback comparisons of its squares. -/
theorem strictChartBaseChangePullbackExchange_eq :
    (strictChartBaseChangeModelHom r f ι₀ ι₁ h).pullbackExchange Λ =
      derivedUnitExchangeSnd
        (Adjunction.derivedAdjunction (upperStarLowerStarAdjunction Λ (traitNearbyModel ι₀ f).j))
        (Adjunction.derivedAdjunction
          (upperStarLowerStarAdjunction Λ (traitNearbyModel ι₁ (chartBaseChangeMap r f)).j))
        (pullbackSquareComparison Λ (strictChartBaseChangeModelHom r f ι₀ ι₁ h).commSq_i).hom
        (pullbackSquareComparison Λ (strictChartBaseChangeModelHom r f ι₀ ι₁ h).commSq_j) := by
  have e : pullbackSquareComparison Λ (strictChartBaseChangeModelHom r f ι₀ ι₁ h).commSq_ε =
      (pullbackSquareComparison Λ (strictChartBaseChangeModelHom r f ι₀ ι₁ h).commSq_j).symm :=
    pullbackSquareComparison_flip Λ (strictChartBaseChangeModelHom r f ι₀ ι₁ h).commSq_j
  unfold NearbyCyclesModel.Hom.pullbackExchange
  rw [e]
  rfl

/-- The first component of the exchange is the pullback comparison of the special fibres. -/
theorem strictChartBaseChangeExchange_hom₁
    (K : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (strictChart ι₀ f)) Ab.{u + 1})
      (condensedRingObj Λ (strictChart ι₀ f)))) :
    L((strictChartBaseChangeSpecial r f ι₀ ι₁ h)^*⟦Λ⟧).map
        ((chartConeTriangleπ₁Iso Λ (ι := ι₀) f).inv.app K) ≫
        ((strictChartBaseChangeExchange r f ι₀ ι₁ h Λ).app K).hom₁ ≫
        (chartConeTriangleπ₁Iso Λ (ι := ι₁) (chartBaseChangeMap r f)).hom.app
          (L(((strictChartBaseChangeModelHom r f ι₀ ι₁ h).total)^*⟦Λ⟧).obj K) =
      (pullbackSquareComparison Λ (strictChartBaseChangeModelHom r f ι₀ ι₁ h).commSq_i).hom.app K :=
  chartChangeExchange_hom₁ Λ (traitNearbyModel ι₀ f).i (traitNearbyModel ι₀ f).j
    (traitNearbyModel ι₁ (chartBaseChangeMap r f)).i (traitNearbyModel ι₁ (chartBaseChangeMap r f)).j
    (strictChartBaseChangeModelHom r f ι₀ ι₁ h).commSq_i
    (strictChartBaseChangeModelHom r f ι₀ ι₁ h).commSq_j K

/-- The second component of the exchange is the pullback exchange of nearby cycles. -/
theorem strictChartBaseChangeExchange_hom₂ (hW : StrictTraitGenericPointsWeaklyEtaleStatement.{u})
    (K : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (strictChart ι₀ f)) Ab.{u + 1})
      (condensedRingObj Λ (strictChart ι₀ f)))) :
    L((strictChartBaseChangeSpecial r f ι₀ ι₁ h)^*⟦Λ⟧).map
        ((chartConeTriangleπ₂Iso Λ (ι := ι₀) f hW).inv.app K) ≫
        ((strictChartBaseChangeExchange r f ι₀ ι₁ h Λ).app K).hom₂ ≫
        (chartConeTriangleπ₂Iso Λ (ι := ι₁) (chartBaseChangeMap r f) hW).hom.app
          (L(((strictChartBaseChangeModelHom r f ι₀ ι₁ h).total)^*⟦Λ⟧).obj K) =
      ((strictChartBaseChangeModelHom r f ι₀ ι₁ h).pullbackExchange Λ).app K := by
  have := weaklyEtale_traitNearbyModel_j hW ι₀ f
  have := weaklyEtale_traitNearbyModel_j hW ι₁ (chartBaseChangeMap r f)
  have : IsIso (strictChartBaseChangeModelHom r f ι₀ ι₁ h).generic :=
    isIso_strictChartBaseChangeGeneric r f ι₀ ι₁ h
  have e := chartChangeExchange_hom₂ Λ (traitNearbyModel ι₀ f).i (traitNearbyModel ι₀ f).j
    (traitNearbyModel ι₁ (chartBaseChangeMap r f)).i (traitNearbyModel ι₁ (chartBaseChangeMap r f)).j
    (strictChartBaseChangeModelHom r f ι₀ ι₁ h).commSq_i
    (strictChartBaseChangeModelHom r f ι₀ ι₁ h).commSq_j K
  rw [strictChartBaseChangePullbackExchange_eq r f ι₀ ι₁ h Λ]
  exact e

section Cone

variable (hW : StrictTraitGenericPointsWeaklyEtaleStatement.{u})
  (B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
    (condensedRingObj Λ X)))

/-- The morphism from the pullback of the cone triangle of specialization of the strict input of
`B` along the map of special fibres to the cone triangle of the strict input of the pullback of
`B` to the changed chart: the exchange of the cone triangles followed by the identification
`strictChartBaseChangeInputIso` of the two strict inputs. -/
def strictChartBaseChangeConeTriangle :
    (L((strictChartBaseChangeSpecial r f ι₀ ι₁ h)^*⟦Λ⟧)).mapTriangle.obj
        ((chartSpecializationCone Λ (ι := ι₀) f hW).triangle (strictChartPullback Λ ι₀ f B)) ⟶
      (chartSpecializationCone Λ (ι := ι₁) (chartBaseChangeMap r f) hW).triangle
        (strictChartPullback Λ ι₁ (chartBaseChangeMap r f) (chartBaseChangePullback r f Λ B)) :=
  FunctorialCone.exchangeTriangle₂
    (catD₀ := ModuleRingedComparison.compactInternalDerivedCategory Λ (strictChartSpecial ι₀ f))
    (catD₁ := ModuleRingedComparison.compactInternalDerivedCategory Λ
      (strictChartSpecial ι₁ (chartBaseChangeMap r f)))
    (chartConeTriangle Λ f) (chartConeTriangleπ₁Iso Λ f) (chartConeTriangleπ₂Iso Λ f hW)
    (chartConeTriangle_mor₁ Λ f hW) (chartConeTriangle_distinguished Λ f)
    (chartConeTriangle Λ (chartBaseChangeMap r f))
    (chartConeTriangleπ₁Iso Λ (chartBaseChangeMap r f))
    (chartConeTriangleπ₂Iso Λ (chartBaseChangeMap r f) hW)
    (chartConeTriangle_mor₁ Λ (chartBaseChangeMap r f) hW)
    (chartConeTriangle_distinguished Λ (chartBaseChangeMap r f))
    _ _ (strictChartBaseChangeExchange r f ι₀ ι₁ h Λ) (strictChartPullback Λ ι₀ f B) _
    (strictChartBaseChangeInputIso r f ι₀ ι₁ h Λ B).hom

/-- The first component of the morphism of cone triangles is the comparison of the special
restrictions of the strict inputs. -/
theorem strictChartBaseChangeConeTriangle_hom₁ :
    (strictChartBaseChangeConeTriangle r f ι₀ ι₁ h Λ hW B).hom₁ =
      strictChartBaseChangeSpecialRestriction r f ι₀ ι₁ h Λ B := by
  refine (FunctorialCone.exchangeTriangle₂_hom₁
    (catD₀ := ModuleRingedComparison.compactInternalDerivedCategory Λ (strictChartSpecial ι₀ f))
    (catD₁ := ModuleRingedComparison.compactInternalDerivedCategory Λ
      (strictChartSpecial ι₁ (chartBaseChangeMap r f)))
    _ _ _ _ _ _ _ _ _ _ _ _ _
    (pullbackSquareComparison Λ (strictChartBaseChangeModelHom r f ι₀ ι₁ h).commSq_i).hom
    (strictChartBaseChangeExchange_hom₁ r f ι₀ ι₁ h Λ) _ _ _).trans ?_
  delta strictChartBaseChangeSpecialRestriction specialInputComparison inputComparison
  extract_lets sq
  generalize_app pullbackSquareComparison => π₁ hπ₁
  generalize_app pullbackSquareComparison => π₂ hπ₂
  have e : π₁ = π₂ := hπ₁.symm.trans hπ₂
  subst e
  rfl

/-- The second component of the morphism of cone triangles is the comparison of nearby cycles:
the pullback exchange followed by nearby cycles of the identification of the strict inputs. -/
theorem strictChartBaseChangeConeTriangle_hom₂ :
    (strictChartBaseChangeConeTriangle r f ι₀ ι₁ h Λ hW B).hom₂ =
      strictChartBaseChangeNearby r f ι₀ ι₁ h Λ B := by
  refine (FunctorialCone.exchangeTriangle₂_hom₂
    (catD₀ := ModuleRingedComparison.compactInternalDerivedCategory Λ (strictChartSpecial ι₀ f))
    (catD₁ := ModuleRingedComparison.compactInternalDerivedCategory Λ
      (strictChartSpecial ι₁ (chartBaseChangeMap r f)))
    _ _ _ _ _ _ _ _ _ _ _ _ _
    ((strictChartBaseChangeModelHom r f ι₀ ι₁ h).pullbackExchange Λ)
    (strictChartBaseChangeExchange_hom₂ r f ι₀ ι₁ h Λ hW) _ _ _).trans ?_
  delta strictChartBaseChangeNearby nearbyInputComparison
  generalize_app NearbyCyclesModel.Hom.pullbackExchange => π₁ hπ₁
  rfl

/-- The third component of the morphism of cone triangles is an isomorphism: both triangles are
distinguished and the first two components are isomorphisms. -/
theorem isIso_strictChartBaseChangeConeTriangle_hom₃ :
    IsIso (strictChartBaseChangeConeTriangle r f ι₀ ι₁ h Λ hW B).hom₃ := by
  obtain ⟨-, -, -, -, hs, hn, -⟩ := strictChartBaseChangeSpecialization_proof r f ι₀ ι₁ h Λ B
  have h₁ := (congrArg IsIso (strictChartBaseChangeConeTriangle_hom₁ r f ι₀ ι₁ h Λ hW B)).mpr hs
  have h₂ := (congrArg IsIso (strictChartBaseChangeConeTriangle_hom₂ r f ι₀ ι₁ h Λ hW B)).mpr hn
  exact isIso₃_of_isIso₁₂ (strictChartBaseChangeConeTriangle r f ι₀ ι₁ h Λ hW B)
    ((L((strictChartBaseChangeSpecial r f ι₀ ι₁ h)^*⟦Λ⟧)).map_distinguished _
      ((chartSpecializationCone Λ f hW).triangle_distinguished _))
    ((chartSpecializationCone Λ _ hW).triangle_distinguished _) h₁ h₂

end Cone

end General

end Langlands.Henniart.Laumon
