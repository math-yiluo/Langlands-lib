import Langlands.Correspondence.Laumon.ChartConeAction
import Langlands.CategoryTheory.UnitExchangeCompose
import Langlands.CategoryTheory.DerivedFactorRealizationChange

/-!
# Exchanges of specialization cones between two charts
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

section TwoCharts

variable {T₀ S₀ G₀ T₁ S₁ G₁ : Scheme.{u}} (i₀ : S₀ ⟶ T₀) (j₀ : G₀ ⟶ T₀) (i₁ : S₁ ⟶ T₁)
  (j₁ : G₁ ⟶ T₁) {gT : T₁ ⟶ T₀} {gS : S₁ ⟶ S₀} {gG : G₁ ⟶ G₀} [IsIso gT]
  (sqi : CommSq i₁ gS gT i₀) (sqj : CommSq gG j₁ j₀ gT)

/-- The exchange of the cone triangles of the units `genUnit` of two charts along a map of the
squares: the first components are compared by the `i`-square, the targets of the units by the
`i`- and `j`-squares. -/
def chartChangeExchange :
    derivedConeTriangle (genUnit Λ i₀ j₀) ⋙ L((gS)^*⟦Λ⟧).mapTriangle ⟶
      L((gT)^*⟦Λ⟧) ⋙ derivedConeTriangle (genUnit Λ i₁ j₁) :=
  derivedConeTriangleExchange (genUnit Λ i₀ j₀) (genUnit Λ i₁ j₁) ((gT)^*⟦Λ⟧) ((gS)^*⟦Λ⟧)
    (upperStarSquareComparison Λ sqi).hom
    (unitExchangeSnd (upperStarLowerStarAdjunction Λ j₀) (upperStarLowerStarAdjunction Λ j₁)
      (upperStarSquareComparison Λ sqi).hom (upperStarSquareComparison Λ sqj))
    (unitExchange_comm _ _ _ _) (upperStarQIso Λ gT) (upperStarQIso Λ gS)

omit [IsIso gT] in
/-- The comparison of a square of pullbacks is computed on complexes by the comparison of the
underlying pullbacks. -/
theorem fstRealization_upperStarSquareComparison :
    FstRealization (upperStarSquareComparison Λ sqi).hom
      (asIso ((i₀)^*⟦Λ⟧).leftDerivedFunctorCounit) (asIso ((i₁)^*⟦Λ⟧).leftDerivedFunctorCounit)
      (upperStarQIso Λ gT) (upperStarQIso Λ gS) (pullbackSquareComparison Λ sqi).hom :=
  fstRealization_of_factorIso₄ (upperStarComp Λ gS i₀) (upperStarComp Λ i₁ gT)
    (by rw [sqi.w]) (pullbackSquareComparison Λ sqi).hom rfl
    (upperStarSquareComparison Λ sqi).hom rfl

omit [IsIso gT] in
/-- The comparison of a `j`-square of pullbacks is computed on complexes by the comparison of
the underlying pullbacks. -/
theorem jRealization_upperStarSquareComparison :
    JRealization (upperStarSquareComparison Λ sqj).hom
      (asIso ((j₀)^*⟦Λ⟧).leftDerivedFunctorCounit) (asIso ((j₁)^*⟦Λ⟧).leftDerivedFunctorCounit)
      (upperStarQIso Λ gT) (upperStarQIso Λ gG) (pullbackSquareComparison Λ sqj).hom :=
  jRealization_of_factorIso₄ (upperStarComp Λ j₁ gT) (upperStarComp Λ gG j₀)
    (by rw [sqj.w]) (pullbackSquareComparison Λ sqj).hom rfl
    (upperStarSquareComparison Λ sqj).hom rfl

/-- The first component of the exchange is the pullback comparison of the `i`-square. -/
theorem chartChangeExchange_hom₁
    (K : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology T₀) Ab.{u + 1})
      (condensedRingObj Λ T₀))) :
    L((gS)^*⟦Λ⟧).map ((unitConeπ₁Iso (upperStarLowerStarAdjunction Λ j₀)
        (asIso ((i₀)^*⟦Λ⟧).leftDerivedFunctorCounit)).inv.app K) ≫
        ((chartChangeExchange Λ i₀ j₀ i₁ j₁ sqi sqj).app K).hom₁ ≫
        (unitConeπ₁Iso (upperStarLowerStarAdjunction Λ j₁)
          (asIso ((i₁)^*⟦Λ⟧).leftDerivedFunctorCounit)).hom.app (L((gT)^*⟦Λ⟧).obj K) =
      (pullbackSquareComparison Λ sqi).hom.app K :=
  unitConeExchange_hom₁ (upperStarLowerStarAdjunction Λ j₀) (upperStarLowerStarAdjunction Λ j₁)
    (upperStarSquareComparison Λ sqi).hom (upperStarSquareComparison Λ sqj)
    (asIso ((i₀)^*⟦Λ⟧).leftDerivedFunctorCounit) (asIso ((i₁)^*⟦Λ⟧).leftDerivedFunctorCounit)
    (upperStarQIso Λ gT) (upperStarQIso Λ gS) (pullbackSquareComparison Λ sqi).hom
    (fstRealization_upperStarSquareComparison Λ i₀ i₁ sqi) K

variable [WeaklyEtale j₀] [WeaklyEtale j₁] [IsIso gG]

set_option maxHeartbeats 1000000 in
/-- The second component of the exchange is the derived exchange of the targets of the units,
built from the pullback comparisons of the `i`- and `j`-squares. -/
theorem chartChangeExchange_hom₂
    (K : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology T₀) Ab.{u + 1})
      (condensedRingObj Λ T₀))) :
    L((gS)^*⟦Λ⟧).map ((unitConeπ₂Iso (upperStarLowerStarAdjunction Λ j₀)
        (asIso ((i₀)^*⟦Λ⟧).leftDerivedFunctorCounit)
        (asIso ((j₀)^*⟦Λ⟧).leftDerivedFunctorCounit)).inv.app K) ≫
        ((chartChangeExchange Λ i₀ j₀ i₁ j₁ sqi sqj).app K).hom₂ ≫
        (unitConeπ₂Iso (upperStarLowerStarAdjunction Λ j₁)
          (asIso ((i₁)^*⟦Λ⟧).leftDerivedFunctorCounit)
          (asIso ((j₁)^*⟦Λ⟧).leftDerivedFunctorCounit)).hom.app (L((gT)^*⟦Λ⟧).obj K) =
      (derivedUnitExchangeSnd (Adjunction.derivedAdjunction (upperStarLowerStarAdjunction Λ j₀))
        (Adjunction.derivedAdjunction (upperStarLowerStarAdjunction Λ j₁))
        (pullbackSquareComparison Λ sqi).hom
        (pullbackSquareComparison Λ sqj)).app K :=
  unitConeExchange_hom₂ (upperStarLowerStarAdjunction Λ j₀) (upperStarLowerStarAdjunction Λ j₁)
    (upperStarSquareComparison Λ sqi).hom (upperStarSquareComparison Λ sqj)
    (asIso ((i₀)^*⟦Λ⟧).leftDerivedFunctorCounit) (asIso ((i₁)^*⟦Λ⟧).leftDerivedFunctorCounit)
    (upperStarQIso Λ gT) (upperStarQIso Λ gS)
    (asIso ((j₀)^*⟦Λ⟧).leftDerivedFunctorCounit) (asIso ((j₁)^*⟦Λ⟧).leftDerivedFunctorCounit)
    (Adjunction.derivedAdjunction (upperStarLowerStarAdjunction Λ j₀))
    (Adjunction.derivedAdjunction (upperStarLowerStarAdjunction Λ j₁))
    (upperStarQIso Λ gG) (pullbackSquareComparison Λ sqi).hom (pullbackSquareComparison Λ sqj)
    (fstRealization_upperStarSquareComparison Λ i₀ i₁ sqi)
    (jRealization_upperStarSquareComparison Λ j₀ j₁ sqj)
    (unitCompat_derivedAdjunction (upperStarLowerStarAdjunction Λ j₁))
    (counitCompat_derivedAdjunction (upperStarLowerStarAdjunction Λ j₀)) K

end TwoCharts

section Endomorphism

variable {T S G : Scheme.{u}} (i : S ⟶ T) (j : G ⟶ T) {gT : T ⟶ T} {gS : S ⟶ S}
  {gG : G ⟶ G} [IsIso gT] (sqi : CommSq i gS gT i) (sqj : CommSq gG j j gT)

/-- The exchange of the cone triangles along an automorphism of the squares of one chart is the
exchange between two copies of the chart. -/
theorem genExchange_eq_chartChangeExchange :
    genExchange Λ i j sqi sqj = chartChangeExchange Λ i j i j sqi sqj :=
  rfl

end Endomorphism

section ThreeCharts

variable {T₀ S₀ G₀ T₁ S₁ G₁ T₂ S₂ G₂ : Scheme.{u}} (i₀ : S₀ ⟶ T₀) (j₀ : G₀ ⟶ T₀)
  (i₁ : S₁ ⟶ T₁) (j₁ : G₁ ⟶ T₁) (i₂ : S₂ ⟶ T₂) (j₂ : G₂ ⟶ T₂)

/-- Vertical pasting of the comparisons of the squares `i₁ ≫ gT₂ = gS₂ ≫ i₀` and
`i₂ ≫ gT₁ = gS₁ ≫ i₁`. -/
theorem upperStarSquareComparison_paste_vert₃ {gT₂ : T₁ ⟶ T₀} {gS₂ : S₁ ⟶ S₀} {gT₁ : T₂ ⟶ T₁}
    {gS₁ : S₂ ⟶ S₁} (sqi₁ : CommSq i₂ gS₁ gT₁ i₁) (sqi₂ : CommSq i₁ gS₂ gT₂ i₀)
    (sqi₃ : CommSq i₂ (gS₁ ≫ gS₂) (gT₁ ≫ gT₂) i₀)
    (N : CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology T₀) Ab.{u + 1})
      (condensedRingObj Λ T₀)) :
    (upperStarSquareComparison Λ sqi₃).hom.app N ≫
        (i₂)^*⟦Λ⟧.map ((upperStarComp Λ gT₁ gT₂).hom.app N) =
      (upperStarComp Λ gS₁ gS₂).hom.app ((i₀)^*⟦Λ⟧.obj N) ≫
        (gS₁)^*⟦Λ⟧.map ((upperStarSquareComparison Λ sqi₂).hom.app N) ≫
        (upperStarSquareComparison Λ sqi₁).hom.app ((gT₂)^*⟦Λ⟧.obj N) := by
  have hW : (i₂)^*⟦Λ⟧.map ((upperStarComp Λ gT₁ gT₂).hom.app N) ≫
      (upperStarSquareComparison Λ sqi₁.flip).hom.app ((gT₂)^*⟦Λ⟧.obj N) ≫
        (gS₁)^*⟦Λ⟧.map ((upperStarSquareComparison Λ sqi₂.flip).hom.app N) =
      (upperStarSquareComparison Λ sqi₃.flip).hom.app N ≫
        (upperStarComp Λ gS₁ gS₂).hom.app ((i₀)^*⟦Λ⟧.obj N) :=
    upperStarSquareComparison_paste Λ sqi₂.flip sqi₁.flip sqi₃.flip N
  rw [upperStarSquareComparison_flip_hom Λ sqi₁, upperStarSquareComparison_flip_hom Λ sqi₂,
    upperStarSquareComparison_flip_hom Λ sqi₃] at hW
  have e₂ : (gS₁)^*⟦Λ⟧.map ((upperStarSquareComparison Λ sqi₂).inv.app N) ≫
      (gS₁)^*⟦Λ⟧.map ((upperStarSquareComparison Λ sqi₂).hom.app N) = 𝟙 _ := by
    rw [← Functor.map_comp, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id]
  rw [← cancel_epi ((upperStarSquareComparison Λ sqi₃).inv.app N), Iso.inv_hom_id_app_assoc,
    ← reassoc_of% hW, reassoc_of% e₂, Iso.inv_hom_id_app]
  exact (Category.comp_id _).symm

variable {gT₂ : T₁ ⟶ T₀} {gS₂ : S₁ ⟶ S₀} {gG₂ : G₁ ⟶ G₀}
  {gT₁ : T₂ ⟶ T₁} {gS₁ : S₂ ⟶ S₁} {gG₁ : G₂ ⟶ G₁}
  {gT₃ : T₂ ⟶ T₀} {gS₃ : S₂ ⟶ S₀} {gG₃ : G₂ ⟶ G₀}
  [IsIso gT₁] [IsIso gT₂] [IsIso gT₃]
  (sqi₁ : CommSq i₂ gS₁ gT₁ i₁) (sqi₂ : CommSq i₁ gS₂ gT₂ i₀) (sqi₃ : CommSq i₂ gS₃ gT₃ i₀)
  (sqj₁ : CommSq gG₁ j₂ j₁ gT₁) (sqj₂ : CommSq gG₂ j₁ j₀ gT₂) (sqj₃ : CommSq gG₃ j₂ j₀ gT₃)
  (eT : gT₁ ≫ gT₂ = gT₃) (eS : gS₁ ≫ gS₂ = gS₃)

/-- **Composition law of the exchanges of the cone triangles between charts**, third component:
for maps of squares from the third chart to the second and from the second to the first, with
composites `gT₁ ≫ gT₂ = gT₃`, `gS₁ ≫ gS₂ = gS₃`, `gG₁ ≫ gG₂ = gG₃`, the exchange along the
composite is the composite of the exchanges, through the composition isomorphisms of the
derived pullbacks. -/
theorem chartChangeExchange_comp_hom₃ (eG : gG₁ ≫ gG₂ = gG₃)
    (K : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology T₀) Ab.{u + 1})
      (condensedRingObj Λ T₀))) :
    ((chartChangeExchange Λ i₀ j₀ i₂ j₂ sqi₃ sqj₃).app K).hom₃ ≫
        ((derivedConeTriangle (genUnit Λ i₂ j₂)).map
          ((leftDerivedUpperStarCompOfEq Λ eT).hom.app K)).hom₃ =
      (leftDerivedUpperStarCompOfEq Λ eS).hom.app
          ((derivedConeTriangle (genUnit Λ i₀ j₀)).obj K).obj₃ ≫
        L((gS₁)^*⟦Λ⟧).map ((chartChangeExchange Λ i₀ j₀ i₁ j₁ sqi₂ sqj₂).app K).hom₃ ≫
        ((chartChangeExchange Λ i₁ j₁ i₂ j₂ sqi₁ sqj₁).app (L((gT₂)^*⟦Λ⟧).obj K)).hom₃ := by
  subst eT eS eG
  have ha := upperStarSquareComparison_paste_vert₃ Λ i₀ i₁ i₂ sqi₁ sqi₂ sqi₃
  have hc : ∀ M, (upperStarSquareComparison Λ sqj₃).hom.app M ≫
      (upperStarComp Λ gG₁ gG₂).hom.app ((j₀)^*⟦Λ⟧.obj M) =
      (j₂)^*⟦Λ⟧.map ((upperStarComp Λ gT₁ gT₂).hom.app M) ≫
        (upperStarSquareComparison Λ sqj₁).hom.app ((gT₂)^*⟦Λ⟧.obj M) ≫
        (gG₁)^*⟦Λ⟧.map ((upperStarSquareComparison Λ sqj₂).hom.app M) :=
    fun M => (upperStarSquareComparison_paste Λ sqj₂ sqj₁ sqj₃ M).symm
  have hb := unitExchangeSnd_paste₃ (upperStarLowerStarAdjunction Λ j₀)
    (upperStarLowerStarAdjunction Λ j₁) (upperStarLowerStarAdjunction Λ j₂)
    (upperStarSquareComparison Λ sqi₁).hom (upperStarSquareComparison Λ sqi₂).hom
    (upperStarSquareComparison Λ sqi₃).hom (upperStarSquareComparison Λ sqj₁)
    (upperStarSquareComparison Λ sqj₂) (upperStarSquareComparison Λ sqj₃)
    (upperStarComp Λ gT₁ gT₂).hom (upperStarComp Λ gS₁ gS₂).hom (upperStarComp Λ gG₁ gG₂).hom
    ha hc
  exact derivedConeTriangleExchange_comp_hom₃ (genUnit Λ i₀ j₀) (genUnit Λ i₁ j₁)
    (genUnit Λ i₂ j₂)
    ((gT₂)^*⟦Λ⟧) ((gS₂)^*⟦Λ⟧) (upperStarSquareComparison Λ sqi₂).hom
    (unitExchangeSnd (upperStarLowerStarAdjunction Λ j₀) (upperStarLowerStarAdjunction Λ j₁)
      (upperStarSquareComparison Λ sqi₂).hom (upperStarSquareComparison Λ sqj₂))
    (unitExchange_comm _ _ _ _)
    ((gT₁)^*⟦Λ⟧) ((gS₁)^*⟦Λ⟧) (upperStarSquareComparison Λ sqi₁).hom
    (unitExchangeSnd (upperStarLowerStarAdjunction Λ j₁) (upperStarLowerStarAdjunction Λ j₂)
      (upperStarSquareComparison Λ sqi₁).hom (upperStarSquareComparison Λ sqj₁))
    (unitExchange_comm _ _ _ _)
    ((gT₁ ≫ gT₂)^*⟦Λ⟧) ((gS₁ ≫ gS₂)^*⟦Λ⟧) (upperStarSquareComparison Λ sqi₃).hom
    (unitExchangeSnd (upperStarLowerStarAdjunction Λ j₀) (upperStarLowerStarAdjunction Λ j₂)
      (upperStarSquareComparison Λ sqi₃).hom (upperStarSquareComparison Λ sqj₃))
    (unitExchange_comm _ _ _ _)
    (upperStarComp Λ gT₁ gT₂).hom (upperStarComp Λ gS₁ gS₂).hom
    (upperStarQIso Λ gT₂) (upperStarQIso Λ gS₂) (upperStarQIso Λ gT₁) (upperStarQIso Λ gS₁)
    (upperStarQIso Λ (gT₁ ≫ gT₂)) (upperStarQIso Λ (gS₁ ≫ gS₂))
    (leftDerivedUpperStarComp Λ gT₁ gT₂).hom (leftDerivedUpperStarComp Λ gS₁ gS₂).hom
    ha hb
    (fun K => leftDerivedUpperStarComp_hom_app_Q Λ gT₁ gT₂ K)
    (fun K => leftDerivedUpperStarComp_hom_app_Q Λ gS₁ gS₂ K) K

end ThreeCharts

end Langlands.Henniart.Laumon
