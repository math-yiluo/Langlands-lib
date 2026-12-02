import Langlands.Correspondence.Laumon.DerivedPullbackOnComplexes
import Langlands.CategoryTheory.DerivedUnitConeExchange
import Langlands.CategoryTheory.DerivedFactorRealization
import Langlands.CategoryTheory.UnitExchangePaste
import Langlands.Correspondence.Laumon.NearbyCyclesGaloisAction

/-!
# Cone exchanges for the pro-étale specialization unit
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

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]

section QIso

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- The derived pullback on the images of complexes: `Q ⋙ Lf^* ≅ f^* ⋙ Q`, with components
`leftDerivedUpperStarObjQIso`. -/
abbrev upperStarQIso :
    DerivedCategory.Q ⋙ L((f)^*⟦Λ⟧) ≅
      ((f)^*⟦Λ⟧).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q :=
  objQNatIso ((f)^*⟦Λ⟧) L((f)^*⟦Λ⟧) (asIso ((f)^*⟦Λ⟧).leftDerivedFunctorCounit)

theorem upperStarQIso_hom_eq :
    (upperStarQIso Λ f).hom =
      Functor.whiskerLeft DerivedCategory.Q (leftDerivedUpperStarIsoMapDerivedCategory Λ f).hom ≫
        ((f)^*⟦Λ⟧).mapDerivedCategoryFactors.hom :=
  NatTrans.ext (funext fun K => leftDerivedUpperStarObjQIso_hom Λ f K)

instance : NatTrans.CommShift (upperStarQIso Λ f).hom ℤ := by
  rw [upperStarQIso_hom_eq]
  infer_instance

end QIso


section Generic

variable {T S G : Scheme.{u}} (i : S ⟶ T) (j : G ⟶ T) {gT : T ⟶ T} {gS : S ⟶ S}
  {gG : G ⟶ G} [IsIso gT] (sqi : CommSq i gS gT i) (sqj : CommSq gG j j gT)

/-- The unit of `j^* ⊣ j_*` followed by `i^*`. -/
abbrev genUnit := whiskeredUnit ((i)^*⟦Λ⟧) (upperStarLowerStarAdjunction Λ j)

omit [IsIso gT] in
instance preservesKInjectiveComplexes_upperStar_of_isIso {X Y : Scheme.{u}} (h : X ⟶ Y)
    [IsIso h] : ((h)^*⟦Λ⟧).PreservesKInjectiveComplexes :=
  haveI : MorphismProperty.ContainsIdentities (@WeaklyEtale : MorphismProperty Scheme.{u}) :=
    MorphismProperty.IsMultiplicative.toContainsIdentities
  haveI : WeaklyEtale h := MorphismProperty.of_isIso @WeaklyEtale h
  preservesKInjectiveComplexes_upperStar Λ h

omit [IsIso gT] in
instance preservesKInjectiveComplexes_upperStar_of_weaklyEtale {X Y : Scheme.{u}} (h : X ⟶ Y)
    [WeaklyEtale h] : ((h)^*⟦Λ⟧).PreservesKInjectiveComplexes :=
  preservesKInjectiveComplexes_upperStar Λ h

omit [IsIso gT] in
instance preservesKInjectiveComplexes_lowerStar' {X Y : Scheme.{u}} (h : X ⟶ Y) :
    ((h)_*⟦Λ⟧).PreservesKInjectiveComplexes :=
  (upperStarLowerStarAdjunction Λ h).preservesKInjectiveComplexes

/-- The exchange of the cone triangles of `genUnit` along an automorphism of the squares. -/
def genExchange :
    derivedConeTriangle (genUnit Λ i j) ⋙ L((gS)^*⟦Λ⟧).mapTriangle ⟶
      L((gT)^*⟦Λ⟧) ⋙ derivedConeTriangle (genUnit Λ i j) :=
  derivedConeTriangleExchange (genUnit Λ i j) (genUnit Λ i j) ((gT)^*⟦Λ⟧) ((gS)^*⟦Λ⟧)
    (upperStarSquareComparison Λ sqi).hom
    (unitExchangeSnd (upperStarLowerStarAdjunction Λ j) (upperStarLowerStarAdjunction Λ j)
      (upperStarSquareComparison Λ sqi).hom (upperStarSquareComparison Λ sqj))
    (unitExchange_comm _ _ _ _) (upperStarQIso Λ gT) (upperStarQIso Λ gS)


/-- The first component of the exchange is the pullback comparison of the `i`-square. -/
theorem genExchange_hom₁
    (K : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology T) Ab.{u + 1})
      (condensedRingObj Λ T))) :
    L((gS)^*⟦Λ⟧).map ((unitConeπ₁Iso (upperStarLowerStarAdjunction Λ j)
        (asIso ((i)^*⟦Λ⟧).leftDerivedFunctorCounit)).inv.app K) ≫
        ((genExchange Λ i j sqi sqj).app K).hom₁ ≫
        (unitConeπ₁Iso (upperStarLowerStarAdjunction Λ j)
          (asIso ((i)^*⟦Λ⟧).leftDerivedFunctorCounit)).hom.app (L((gT)^*⟦Λ⟧).obj K) =
      (pullbackSquareComparison Λ sqi).hom.app K :=
  unitConeExchange_hom₁ (upperStarLowerStarAdjunction Λ j) (upperStarLowerStarAdjunction Λ j)
    (upperStarSquareComparison Λ sqi).hom (upperStarSquareComparison Λ sqj)
    (asIso ((i)^*⟦Λ⟧).leftDerivedFunctorCounit) (asIso ((i)^*⟦Λ⟧).leftDerivedFunctorCounit)
    (upperStarQIso Λ gT) (upperStarQIso Λ gS) (pullbackSquareComparison Λ sqi).hom
    (fstRealization_of_factorIso (upperStarComp Λ gS i) (upperStarComp Λ i gT)
      (by rw [sqi.w]) (pullbackSquareComparison Λ sqi).hom rfl
      (upperStarSquareComparison Λ sqi).hom rfl) K




variable [WeaklyEtale j] [IsIso gG]

set_option maxHeartbeats 1000000 in
/-- The second component of the exchange is the derived exchange of the targets of the units,
built from the pullback comparisons of the `i`- and `j`-squares. -/
theorem genExchange_hom₂
    (K : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology T) Ab.{u + 1})
      (condensedRingObj Λ T))) :
    L((gS)^*⟦Λ⟧).map ((unitConeπ₂Iso (upperStarLowerStarAdjunction Λ j)
        (asIso ((i)^*⟦Λ⟧).leftDerivedFunctorCounit)
        (asIso ((j)^*⟦Λ⟧).leftDerivedFunctorCounit)).inv.app K) ≫
        ((derivedConeTriangleExchange (whiskeredUnit ((i)^*⟦Λ⟧) (upperStarLowerStarAdjunction Λ j))
          (whiskeredUnit ((i)^*⟦Λ⟧) (upperStarLowerStarAdjunction Λ j)) ((gT)^*⟦Λ⟧) ((gS)^*⟦Λ⟧)
          (upperStarSquareComparison Λ sqi).hom
          (unitExchangeSnd (upperStarLowerStarAdjunction Λ j) (upperStarLowerStarAdjunction Λ j)
            (upperStarSquareComparison Λ sqi).hom (upperStarSquareComparison Λ sqj))
          (unitExchange_comm _ _ _ _) (upperStarQIso Λ gT) (upperStarQIso Λ gS)).app K).hom₂ ≫
        (unitConeπ₂Iso (upperStarLowerStarAdjunction Λ j)
          (asIso ((i)^*⟦Λ⟧).leftDerivedFunctorCounit)
          (asIso ((j)^*⟦Λ⟧).leftDerivedFunctorCounit)).hom.app (L((gT)^*⟦Λ⟧).obj K) =
      (derivedUnitExchangeSnd (Adjunction.derivedAdjunction (upperStarLowerStarAdjunction Λ j))
        (Adjunction.derivedAdjunction (upperStarLowerStarAdjunction Λ j))
        (pullbackSquareComparison Λ sqi).hom
        (pullbackSquareComparison Λ sqj)).app K :=
  unitConeExchange_hom₂ (upperStarLowerStarAdjunction Λ j) (upperStarLowerStarAdjunction Λ j)
    (upperStarSquareComparison Λ sqi).hom (upperStarSquareComparison Λ sqj)
    (asIso ((i)^*⟦Λ⟧).leftDerivedFunctorCounit) (asIso ((i)^*⟦Λ⟧).leftDerivedFunctorCounit)
    (upperStarQIso Λ gT) (upperStarQIso Λ gS)
    (asIso ((j)^*⟦Λ⟧).leftDerivedFunctorCounit) (asIso ((j)^*⟦Λ⟧).leftDerivedFunctorCounit)
    (Adjunction.derivedAdjunction (upperStarLowerStarAdjunction Λ j))
    (Adjunction.derivedAdjunction (upperStarLowerStarAdjunction Λ j))
    (upperStarQIso Λ gG) (pullbackSquareComparison Λ sqi).hom (pullbackSquareComparison Λ sqj)
    (fstRealization_of_factorIso (upperStarComp Λ gS i) (upperStarComp Λ i gT)
      (by rw [sqi.w]) (pullbackSquareComparison Λ sqi).hom rfl
      (upperStarSquareComparison Λ sqi).hom rfl)
    (jRealization_of_factorIso (upperStarComp Λ j gT) (upperStarComp Λ gG j)
      (by rw [sqj.w]) (pullbackSquareComparison Λ sqj).hom rfl
      (upperStarSquareComparison Λ sqj).hom rfl)
    (unitCompat_derivedAdjunction (upperStarLowerStarAdjunction Λ j))
    (counitCompat_derivedAdjunction (upperStarLowerStarAdjunction Λ j)) K

end Generic

section GenericComp

variable {T S G : Scheme.{u}} (i : S ⟶ T) (j : G ⟶ T)

/-- The comparison of the transposed square is the inverse comparison. -/
theorem upperStarSquareComparison_flip_hom {X Y X' Y' : Scheme.{u}} {f : X ⟶ Y} {g : Y' ⟶ Y}
    {f' : X' ⟶ Y'} {g' : X' ⟶ X} (sq : CommSq g' f' f g) :
    (upperStarSquareComparison Λ sq.flip).hom = (upperStarSquareComparison Λ sq).inv := by
  rw [upperStarSquareComparison, upperStarSquareComparison]
  simp only [Iso.trans_inv, Iso.trans_hom, Iso.symm_inv, Iso.symm_hom, eqToIso.inv, eqToIso.hom,
    Category.assoc]

/-- Vertical pasting of the comparisons of the squares `i ≫ gT = gS ≫ i`. -/
theorem upperStarSquareComparison_paste_vert {gT₁ gT₂ : T ⟶ T} {gS₁ gS₂ : S ⟶ S}
    (sqi₁ : CommSq i gS₁ gT₁ i) (sqi₂ : CommSq i gS₂ gT₂ i)
    (sqi₃ : CommSq i (gS₁ ≫ gS₂) (gT₁ ≫ gT₂) i)
    (N : CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology T) Ab.{u + 1}) (condensedRingObj Λ T)) :
    (upperStarSquareComparison Λ sqi₃).hom.app N ≫
        (i)^*⟦Λ⟧.map ((upperStarComp Λ gT₁ gT₂).hom.app N) =
      (upperStarComp Λ gS₁ gS₂).hom.app ((i)^*⟦Λ⟧.obj N) ≫
        (gS₁)^*⟦Λ⟧.map ((upperStarSquareComparison Λ sqi₂).hom.app N) ≫
        (upperStarSquareComparison Λ sqi₁).hom.app ((gT₂)^*⟦Λ⟧.obj N) := by
  have hW : (i)^*⟦Λ⟧.map ((upperStarComp Λ gT₁ gT₂).hom.app N) ≫
      (upperStarSquareComparison Λ sqi₁.flip).hom.app ((gT₂)^*⟦Λ⟧.obj N) ≫
        (gS₁)^*⟦Λ⟧.map ((upperStarSquareComparison Λ sqi₂.flip).hom.app N) =
      (upperStarSquareComparison Λ sqi₃.flip).hom.app N ≫
        (upperStarComp Λ gS₁ gS₂).hom.app ((i)^*⟦Λ⟧.obj N) :=
    upperStarSquareComparison_paste Λ sqi₂.flip sqi₁.flip sqi₃.flip N
  rw [upperStarSquareComparison_flip_hom Λ sqi₁, upperStarSquareComparison_flip_hom Λ sqi₂,
    upperStarSquareComparison_flip_hom Λ sqi₃] at hW
  have e₂ : (gS₁)^*⟦Λ⟧.map ((upperStarSquareComparison Λ sqi₂).inv.app N) ≫
      (gS₁)^*⟦Λ⟧.map ((upperStarSquareComparison Λ sqi₂).hom.app N) = 𝟙 _ := by
    rw [← Functor.map_comp, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id]
  rw [← cancel_epi ((upperStarSquareComparison Λ sqi₃).inv.app N), Iso.inv_hom_id_app_assoc,
    ← reassoc_of% hW, reassoc_of% e₂, Iso.inv_hom_id_app]
  exact (Category.comp_id _).symm

variable {gT₁ gT₂ gT₃ : T ⟶ T} {gS₁ gS₂ gS₃ : S ⟶ S} {gG₁ gG₂ gG₃ : G ⟶ G}
  [IsIso gT₁] [IsIso gT₂] [IsIso gT₃]
  (sqi₁ : CommSq i gS₁ gT₁ i) (sqi₂ : CommSq i gS₂ gT₂ i) (sqi₃ : CommSq i gS₃ gT₃ i)
  (sqj₁ : CommSq gG₁ j j gT₁) (sqj₂ : CommSq gG₂ j j gT₂) (sqj₃ : CommSq gG₃ j j gT₃)
  (eT : gT₁ ≫ gT₂ = gT₃) (eS : gS₁ ≫ gS₂ = gS₃)

/-- **Composition law of the exchanges of the cone triangles**, third component: for
automorphism data with `gT₁ ≫ gT₂ = gT₃`, `gS₁ ≫ gS₂ = gS₃`, `gG₁ ≫ gG₂ = gG₃`, the exchange
of the composite is the composite of the exchanges, through the composition isomorphisms of the
derived pullbacks. -/
theorem genExchange_comp_hom₃ (eG : gG₁ ≫ gG₂ = gG₃)
    (K : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology T) Ab.{u + 1})
      (condensedRingObj Λ T))) :
    ((genExchange Λ i j sqi₃ sqj₃).app K).hom₃ ≫
        ((derivedConeTriangle (genUnit Λ i j)).map
          ((leftDerivedUpperStarCompOfEq Λ eT).hom.app K)).hom₃ =
      (leftDerivedUpperStarCompOfEq Λ eS).hom.app
          ((derivedConeTriangle (genUnit Λ i j)).obj K).obj₃ ≫
        L((gS₁)^*⟦Λ⟧).map ((genExchange Λ i j sqi₂ sqj₂).app K).hom₃ ≫
        ((genExchange Λ i j sqi₁ sqj₁).app (L((gT₂)^*⟦Λ⟧).obj K)).hom₃ := by
  subst eT eS eG
  have ha := upperStarSquareComparison_paste_vert Λ i sqi₁ sqi₂ sqi₃
  have hc : ∀ M, (upperStarSquareComparison Λ sqj₃).hom.app M ≫
      (upperStarComp Λ gG₁ gG₂).hom.app ((j)^*⟦Λ⟧.obj M) =
      (j)^*⟦Λ⟧.map ((upperStarComp Λ gT₁ gT₂).hom.app M) ≫
        (upperStarSquareComparison Λ sqj₁).hom.app ((gT₂)^*⟦Λ⟧.obj M) ≫
        (gG₁)^*⟦Λ⟧.map ((upperStarSquareComparison Λ sqj₂).hom.app M) :=
    fun M => (upperStarSquareComparison_paste Λ sqj₂ sqj₁ sqj₃ M).symm
  have hb := unitExchangeSnd_paste (upperStarLowerStarAdjunction Λ j)
    (upperStarSquareComparison Λ sqi₁).hom (upperStarSquareComparison Λ sqi₂).hom
    (upperStarSquareComparison Λ sqi₃).hom (upperStarSquareComparison Λ sqj₁)
    (upperStarSquareComparison Λ sqj₂) (upperStarSquareComparison Λ sqj₃)
    (upperStarComp Λ gT₁ gT₂).hom (upperStarComp Λ gS₁ gS₂).hom (upperStarComp Λ gG₁ gG₂).hom
    ha hc
  exact derivedConeTriangleExchange_comp_hom₃ (genUnit Λ i j) (genUnit Λ i j) (genUnit Λ i j)
    ((gT₂)^*⟦Λ⟧) ((gS₂)^*⟦Λ⟧) (upperStarSquareComparison Λ sqi₂).hom
    (unitExchangeSnd (upperStarLowerStarAdjunction Λ j) (upperStarLowerStarAdjunction Λ j)
      (upperStarSquareComparison Λ sqi₂).hom (upperStarSquareComparison Λ sqj₂))
    (unitExchange_comm _ _ _ _)
    ((gT₁)^*⟦Λ⟧) ((gS₁)^*⟦Λ⟧) (upperStarSquareComparison Λ sqi₁).hom
    (unitExchangeSnd (upperStarLowerStarAdjunction Λ j) (upperStarLowerStarAdjunction Λ j)
      (upperStarSquareComparison Λ sqi₁).hom (upperStarSquareComparison Λ sqj₁))
    (unitExchange_comm _ _ _ _)
    ((gT₁ ≫ gT₂)^*⟦Λ⟧) ((gS₁ ≫ gS₂)^*⟦Λ⟧) (upperStarSquareComparison Λ sqi₃).hom
    (unitExchangeSnd (upperStarLowerStarAdjunction Λ j) (upperStarLowerStarAdjunction Λ j)
      (upperStarSquareComparison Λ sqi₃).hom (upperStarSquareComparison Λ sqj₃))
    (unitExchange_comm _ _ _ _)
    (upperStarComp Λ gT₁ gT₂).hom (upperStarComp Λ gS₁ gS₂).hom
    (upperStarQIso Λ gT₂) (upperStarQIso Λ gS₂) (upperStarQIso Λ gT₁) (upperStarQIso Λ gS₁)
    (upperStarQIso Λ (gT₁ ≫ gT₂)) (upperStarQIso Λ (gS₁ ≫ gS₂))
    (leftDerivedUpperStarComp Λ gT₁ gT₂).hom (leftDerivedUpperStarComp Λ gS₁ gS₂).hom
    ha hb
    (fun K => leftDerivedUpperStarComp_hom_app_Q Λ gT₁ gT₂ K)
    (fun K => leftDerivedUpperStarComp_hom_app_Q Λ gS₁ gS₂ K) K

end GenericComp

end Langlands.Henniart.Laumon
