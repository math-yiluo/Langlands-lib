import Langlands.Correspondence.Laumon.ChartConeAction
import Langlands.CategoryTheory.FunctorialConeExchange
import Langlands.Correspondence.Laumon.ChartSpecializationCone

/-!
# Arithmetic exchange on a strict chart
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Pretriangulated MonoidalCategory

open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric

attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

attribute [-instance] AlgebraicGeometry.ProEtale.ModuleRingedComparison.compactInternalHasDerivedCategory
  AlgebraicGeometry.ProEtale.ModuleRingedComparison.compactInternalDerivedCategory
  AlgebraicGeometry.ProEtale.ModuleRingedComparison.compactInternalDerivedMonoidal
  AlgebraicGeometry.ProEtale.ModuleRingedComparison.compactInternalDerivedMonoidalStruct

attribute [-instance] CategoryTheory.Mod.instPreadditive

namespace Langlands.Henniart.Laumon

open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing

open Langlands.DerivedCone

open Langlands.CategoryTheory (FunctorialCone)

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
  {k : Type u} [Field k] {A : Type u} [CommRing A] {ι : A →+* endStrictRing k} {X : Scheme.{u}}
  (f : X ⟶ Spec (.of A))

/-- The pullback exchange of the arithmetic automorphism of the chart model is the derived
exchange of the targets of the units, built from the pullback comparisons of its squares. -/
theorem traitPullbackExchange_eq (σ : Gal(endGenericClosure k/endField k))
    (hσ : (strictRingGalois σ).comp ι = ι) :
    (traitNearbyModelGalois f σ hσ).pullbackExchange Λ =
      derivedUnitExchangeSnd
        (Adjunction.derivedAdjunction (upperStarLowerStarAdjunction Λ (traitNearbyModel ι f).j))
        (Adjunction.derivedAdjunction (upperStarLowerStarAdjunction Λ (traitNearbyModel ι f).j))
        (pullbackSquareComparison Λ (traitNearbyModelGalois f σ hσ).commSq_i).hom
        (pullbackSquareComparison Λ (traitNearbyModelGalois f σ hσ).commSq_j) := by
  have e : pullbackSquareComparison Λ (traitNearbyModelGalois f σ hσ).commSq_ε =
      (pullbackSquareComparison Λ (traitNearbyModelGalois f σ hσ).commSq_j).symm :=
    pullbackSquareComparison_flip Λ (traitNearbyModelGalois f σ hσ).commSq_j
  unfold NearbyCyclesModel.Hom.pullbackExchange
  rw [e]
  rfl

/-- The arithmetic automorphism of the chart model is an isomorphism on the total spaces. -/
instance isIso_traitNearbyModelGalois_total (σ : Gal(endGenericClosure k/endField k))
    (hσ : (strictRingGalois σ).comp ι = ι) : IsIso (traitNearbyModelGalois f σ hσ).total :=
  isIso_strictChartGalois σ hσ

/-- The arithmetic automorphism of the chart model is an isomorphism on the generic fibres. -/
instance isIso_traitNearbyModelGalois_generic (σ : Gal(endGenericClosure k/endField k))
    (hσ : (strictRingGalois σ).comp ι = ι) : IsIso (traitNearbyModelGalois f σ hσ).generic :=
  isIso_traitNearbyGenericGalois σ hσ

/-- The triangles of the unit for the geometric generic fibre of the strict chart. -/
abbrev traitConeTriangle :=
  derivedConeTriangle (genUnit Λ (traitNearbyModel ι f).i (traitNearbyModel ι f).j)

/-- The exchange of the cone triangles along the arithmetic automorphism of the chart. -/
def chartExchange (σ : Gal(endGenericClosure k/endField k))
    (hσ : (strictRingGalois σ).comp ι = ι) :
    traitConeTriangle Λ f ⋙ L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧).mapTriangle ⟶
      L(((traitNearbyModelGalois f σ hσ).total)^*⟦Λ⟧) ⋙ traitConeTriangle Λ f :=
  genExchange Λ (traitNearbyModel ι f).i (traitNearbyModel ι f).j
    (traitNearbyModelGalois f σ hσ).commSq_i (traitNearbyModelGalois f σ hσ).commSq_j

/-- The first component of the exchange is the pullback comparison of the special fibres. -/
theorem chartExchange_hom₁ (σ : Gal(endGenericClosure k/endField k))
    (hσ : (strictRingGalois σ).comp ι = ι)
    (K : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (traitNearbyModel ι f).total) Ab.{u + 1})
      (condensedRingObj Λ (traitNearbyModel ι f).total))) :
    L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧).map ((chartConeTriangleπ₁Iso Λ f).inv.app K) ≫
        ((chartExchange Λ f σ hσ).app K).hom₁ ≫
        (chartConeTriangleπ₁Iso Λ f).hom.app
          (L(((traitNearbyModelGalois f σ hσ).total)^*⟦Λ⟧).obj K) =
      (pullbackSquareComparison Λ (traitNearbyModelGalois f σ hσ).commSq_i).hom.app K :=
  genExchange_hom₁ Λ (traitNearbyModel ι f).i (traitNearbyModel ι f).j
    (traitNearbyModelGalois f σ hσ).commSq_i (traitNearbyModelGalois f σ hσ).commSq_j K

/-- The second component of the exchange is the pullback exchange of nearby cycles. -/
theorem chartExchange_hom₂ (h : StrictTraitGenericPointsWeaklyEtaleStatement.{u})
    (σ : Gal(endGenericClosure k/endField k)) (hσ : (strictRingGalois σ).comp ι = ι)
    (K : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (traitNearbyModel ι f).total) Ab.{u + 1})
      (condensedRingObj Λ (traitNearbyModel ι f).total))) :
    L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧).map ((chartConeTriangleπ₂Iso Λ f h).inv.app K) ≫
        ((chartExchange Λ f σ hσ).app K).hom₂ ≫
        (chartConeTriangleπ₂Iso Λ f h).hom.app
          (L(((traitNearbyModelGalois f σ hσ).total)^*⟦Λ⟧).obj K) =
      ((traitNearbyModelGalois f σ hσ).pullbackExchange Λ).app K := by
  have := weaklyEtale_traitNearbyModel_j h ι f
  have e := genExchange_hom₂ Λ (traitNearbyModel ι f).i (traitNearbyModel ι f).j
    (traitNearbyModelGalois f σ hσ).commSq_i (traitNearbyModelGalois f σ hσ).commSq_j K
  rw [traitPullbackExchange_eq Λ f σ hσ]
  exact e

/-- The action `L(s_σ)^* Φ'(B^nr) ⟶ Φ'(B^nr)` on the third vertices of the cone triangles: the
exchange followed by the inverse of `L(p)^* ≅ L(p)^* ⋙ L(g_σ)^*`. -/
def chartAct
    (B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj Λ X)))
    (σ : Gal(endGenericClosure k/endField k)) (hσ : (strictRingGalois σ).comp ι = ι) :=
  FunctorialCone.exchangeAct
    (derivedConeTriangle (genUnit Λ (traitNearbyModel ι f).i (traitNearbyModel ι f).j))
    (genExchange Λ (traitNearbyModel ι f).i (traitNearbyModel ι f).j
      (traitNearbyModelGalois f σ hσ).commSq_i (traitNearbyModelGalois f σ hσ).commSq_j)
    (strictChartPullback Λ ι f B)
    ((leftDerivedUpperStarCompOfEq Λ
      (strictChartGalois_projection (ι := ι) (f := f) σ hσ)).inv.app B)

/-- The generic Galois maps of the chart models compose. -/
theorem traitNearbyModelGalois_generic_mul (σ σ' : Gal(endGenericClosure k/endField k))
    (hσ : (strictRingGalois σ).comp ι = ι) (hσ' : (strictRingGalois σ').comp ι = ι)
    (hσσ' : (strictRingGalois (σ * σ')).comp ι = ι) :
    (traitNearbyModelGalois f σ hσ).generic ≫ (traitNearbyModelGalois f σ' hσ').generic =
      (traitNearbyModelGalois f (σ * σ') hσσ').generic :=
  traitNearbyGenericGalois_mul σ σ' hσ hσ' hσσ'

/-- The total Galois maps of the chart models compose. -/
theorem traitNearbyModelGalois_total_mul (σ σ' : Gal(endGenericClosure k/endField k))
    (hσ : (strictRingGalois σ).comp ι = ι) (hσ' : (strictRingGalois σ').comp ι = ι)
    (hσσ' : (strictRingGalois (σ * σ')).comp ι = ι) :
    (traitNearbyModelGalois f σ hσ).total ≫ (traitNearbyModelGalois f σ' hσ').total =
      (traitNearbyModelGalois f (σ * σ') hσσ').total :=
  strictChartGalois_mul σ σ' hσ hσ' hσσ'

/-- The composition law of the exchanges on the third vertices. -/
theorem chartExchange_comp_hom₃
    (P : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (traitNearbyModel ι f).total) Ab.{u + 1})
      (condensedRingObj Λ (traitNearbyModel ι f).total)))
    (σ σ' : Gal(endGenericClosure k/endField k)) (hσ : (strictRingGalois σ).comp ι = ι)
    (hσ' : (strictRingGalois σ').comp ι = ι) (hσσ' : (strictRingGalois (σ * σ')).comp ι = ι) :
    ((genExchange Λ (traitNearbyModel ι f).i (traitNearbyModel ι f).j
      (traitNearbyModelGalois f (σ * σ') hσσ').commSq_i
      (traitNearbyModelGalois f (σ * σ') hσσ').commSq_j).app P).hom₃ ≫
        ((derivedConeTriangle (genUnit Λ (traitNearbyModel ι f).i (traitNearbyModel ι f).j)).map
          ((leftDerivedUpperStarCompOfEq Λ
            (traitNearbyModelGalois_total_mul f σ σ' hσ hσ' hσσ')).hom.app P)).hom₃ =
      (leftDerivedUpperStarCompOfEq Λ (strictChartSpecialGalois_mul σ σ' hσ hσ' hσσ')).hom.app
          ((derivedConeTriangle (genUnit Λ (traitNearbyModel ι f).i (traitNearbyModel ι f).j)).obj P).obj₃ ≫
        L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧).map
          ((genExchange Λ (traitNearbyModel ι f).i (traitNearbyModel ι f).j
            (traitNearbyModelGalois f σ' hσ').commSq_i
            (traitNearbyModelGalois f σ' hσ').commSq_j).app P).hom₃ ≫
        ((genExchange Λ (traitNearbyModel ι f).i (traitNearbyModel ι f).j
          (traitNearbyModelGalois f σ hσ).commSq_i (traitNearbyModelGalois f σ hσ).commSq_j).app
          (L(((traitNearbyModelGalois f σ' hσ').total)^*⟦Λ⟧).obj P)).hom₃ :=
  genExchange_comp_hom₃ Λ (traitNearbyModel ι f).i (traitNearbyModel ι f).j
    (traitNearbyModelGalois f σ hσ).commSq_i (traitNearbyModelGalois f σ' hσ').commSq_i
    (traitNearbyModelGalois f (σ * σ') hσσ').commSq_i
    (traitNearbyModelGalois f σ hσ).commSq_j (traitNearbyModelGalois f σ' hσ').commSq_j
    (traitNearbyModelGalois f (σ * σ') hσσ').commSq_j
    (traitNearbyModelGalois_total_mul f σ σ' hσ hσ' hσσ')
    (strictChartSpecialGalois_mul σ σ' hσ hσ' hσσ')
    (traitNearbyModelGalois_generic_mul f σ σ' hσ hσ' hσσ') P

/-- **Composition law of the action**: the action of `σ * σ'` is the composite of the actions of
`σ'` and `σ`, through `L(s_σ ≫ s_σ')^* ≅ L(s_σ')^* ⋙ L(s_σ)^*`. -/
theorem chartAct_mul
    (B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj Λ X)))
    (σ σ' : Gal(endGenericClosure k/endField k)) (hσ : (strictRingGalois σ).comp ι = ι)
    (hσ' : (strictRingGalois σ').comp ι = ι) (hσσ' : (strictRingGalois (σ * σ')).comp ι = ι) :
    chartAct Λ f B (σ * σ') hσσ' =
      (leftDerivedUpperStarCompOfEq Λ (strictChartSpecialGalois_mul σ σ' hσ hσ' hσσ')).hom.app _ ≫
        L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧).map (chartAct Λ f B σ' hσ') ≫
        chartAct Λ f B σ hσ := by
  have law := FunctorialCone.exchange_hom₃_comp
      (derivedConeTriangle (genUnit Λ (traitNearbyModel ι f).i (traitNearbyModel ι f).j))
      (genExchange Λ (traitNearbyModel ι f).i (traitNearbyModel ι f).j
        (traitNearbyModelGalois f σ hσ).commSq_i (traitNearbyModelGalois f σ hσ).commSq_j)
      (genExchange Λ (traitNearbyModel ι f).i (traitNearbyModel ι f).j
        (traitNearbyModelGalois f σ' hσ').commSq_i (traitNearbyModelGalois f σ' hσ').commSq_j)
      (genExchange Λ (traitNearbyModel ι f).i (traitNearbyModel ι f).j
        (traitNearbyModelGalois f (σ * σ') hσσ').commSq_i
        (traitNearbyModelGalois f (σ * σ') hσσ').commSq_j)
      (leftDerivedUpperStarCompOfEq Λ (strictChartSpecialGalois_mul σ σ' hσ hσ' hσσ')).hom
      (leftDerivedUpperStarCompOfEq Λ (traitNearbyModelGalois_total_mul f σ σ' hσ hσ' hσσ')).hom
      (strictChartPullback Λ ι f B)
      ((leftDerivedUpperStarCompOfEq Λ
        (strictChartGalois_projection (ι := ι) (f := f) σ hσ)).inv.app B)
      ((leftDerivedUpperStarCompOfEq Λ
        (strictChartGalois_projection (ι := ι) (f := f) σ' hσ')).inv.app B)
      ((leftDerivedUpperStarCompOfEq Λ
        (strictChartGalois_projection (ι := ι) (f := f) (σ * σ') hσσ')).inv.app B)
      (chartExchange_comp_hom₃ Λ f (strictChartPullback Λ ι f B) σ σ' hσ hσ' hσσ')
      (leftDerivedUpperStarCompOfEq_inv_app_assoc_of_heq Λ
        (traitNearbyModelGalois_total_mul f σ σ' hσ hσ' hσσ')
        (strictChartGalois_projection (ι := ι) (f := f) σ' hσ')
        (strictChartGalois_projection (ι := ι) (f := f) (σ * σ') hσσ')
        (strictChartGalois_projection (ι := ι) (f := f) σ hσ) B (strictChartPullback Λ ι f B) rfl
        ((leftDerivedUpperStarCompOfEq Λ
          (strictChartGalois_projection (ι := ι) (f := f) σ' hσ')).inv.app B)
        ((leftDerivedUpperStarCompOfEq Λ
          (strictChartGalois_projection (ι := ι) (f := f) σ hσ)).inv.app B)
        ((leftDerivedUpperStarCompOfEq Λ
          (strictChartGalois_projection (ι := ι) (f := f) (σ * σ') hσσ')).inv.app B)
        HEq.rfl HEq.rfl HEq.rfl)
  exact law

/-- The composition law of the action for every `τ` equal to `σ * σ'`. -/
theorem chartAct_mul_of_eq
    (B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj Λ X)))
    (σ σ' τ : Gal(endGenericClosure k/endField k)) (hσ : (strictRingGalois σ).comp ι = ι)
    (hσ' : (strictRingGalois σ').comp ι = ι) (hτ : (strictRingGalois τ).comp ι = ι)
    (hτσ : τ = σ * σ') :
    ∃ e : strictChartSpecialGalois f σ hσ ≫ strictChartSpecialGalois f σ' hσ' =
        strictChartSpecialGalois f τ hτ,
      chartAct Λ f B τ hτ = (leftDerivedUpperStarCompOfEq Λ e).hom.app _ ≫
        L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧).map (chartAct Λ f B σ' hσ') ≫
        chartAct Λ f B σ hσ := by
  subst hτσ
  exact ⟨strictChartSpecialGalois_mul σ σ' hσ hσ' hτ, chartAct_mul Λ f B σ σ' hσ hσ' hτ⟩

/-- **Naturality of the action** in the complex `B` on `X`. -/
theorem chartAct_naturality
    {B B' : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj Λ X))} (g : B ⟶ B')
    (σ : Gal(endGenericClosure k/endField k)) (hσ : (strictRingGalois σ).comp ι = ι) :
    L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧).map
        ((derivedConeTriangle (genUnit Λ (traitNearbyModel ι f).i (traitNearbyModel ι f).j)).map
          (L((strictChartProjection ι f)^*⟦Λ⟧).map g)).hom₃ ≫ chartAct Λ f B' σ hσ =
      chartAct Λ f B σ hσ ≫
        ((derivedConeTriangle (genUnit Λ (traitNearbyModel ι f).i (traitNearbyModel ι f).j)).map
          (L((strictChartProjection ι f)^*⟦Λ⟧).map g)).hom₃ := by
  have law := FunctorialCone.exchangeAct_naturality
    (derivedConeTriangle (genUnit Λ (traitNearbyModel ι f).i (traitNearbyModel ι f).j))
    (genExchange Λ (traitNearbyModel ι f).i (traitNearbyModel ι f).j
      (traitNearbyModelGalois f σ hσ).commSq_i (traitNearbyModelGalois f σ hσ).commSq_j)
    L((strictChartProjection ι f)^*⟦Λ⟧)
    (leftDerivedUpperStarCompOfEq Λ (strictChartGalois_projection (ι := ι) (f := f) σ hσ)).inv g
  exact law

end Langlands.Henniart.Laumon
