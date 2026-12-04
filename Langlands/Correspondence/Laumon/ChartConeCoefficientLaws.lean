import Langlands.Correspondence.Laumon.ChartConeCoefficients
import Langlands.Correspondence.Laumon.SpecializationConeRestrictionComp
import Langlands.Correspondence.Laumon.SpecializationConeCoefficientPullback
import Langlands.Correspondence.Laumon.NearbyCycleCoefficientsProof
import Langlands.Tactic.GeneralizeUnchecked

/-!
# Compatibility laws for the coefficient comparisons of strict-chart cones
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Pretriangulated
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing Langlands.DerivedCone
open Langlands.CategoryTheory (FunctorialCone)

private theorem action_coefficient_aux {T T' S S' X X' : Type*}
    [Category* T] [Category* T'] [Category* S] [Category* S'] [Category* X] [Category* X']
    {F : T ⥤ S} {F' : T' ⥤ S'} {TT : T ⥤ T'} {TS : S ⥤ S'} {TX : X ⥤ X'}
    {P : X ⥤ T} {P' : X' ⥤ T'} {Gt : T ⥤ T} {Gt' : T' ⥤ T'} {Gs : S ⥤ S} {Gs' : S' ⥤ S'}
    (v : P ⋙ TT ≅ TX ⋙ P') (vt : Gt ⋙ TT ≅ TT ⋙ Gt') (vs : Gs ⋙ TS ≅ TS ⋙ Gs')
    (E : F ⋙ Gs ⟶ Gt ⋙ F) (E' : F' ⋙ Gs' ⟶ Gt' ⋙ F') (C : F ⋙ TS ⟶ TT ⋙ F')
    (d : P ≅ P ⋙ Gt) (d' : P' ≅ P' ⋙ Gt')
    (hE : ∀ K, TS.map (E.app K) ≫ C.app (Gt.obj K) ≫ F'.map (vt.hom.app K) =
      vs.hom.app (F.obj K) ≫ Gs'.map (C.app K) ≫ E'.app (TT.obj K))
    (hP : ∀ B, v.hom.app B ≫ d'.hom.app (TX.obj B) =
      TT.map (d.hom.app B) ≫ vt.hom.app (P.obj B) ≫ Gt'.map (v.hom.app B)) (B : X) :
    TS.map (E.app (P.obj B) ≫ F.map (d.inv.app B)) ≫ C.app (P.obj B) ≫ F'.map (v.hom.app B) =
      vs.hom.app (F.obj (P.obj B)) ≫ Gs'.map (C.app (P.obj B) ≫ F'.map (v.hom.app B)) ≫
        (E'.app (P'.obj (TX.obj B)) ≫ F'.map (d'.inv.app (TX.obj B))) := by
  have hn := C.naturality (d.inv.app B)
  have he := E'.naturality (v.hom.app B)
  have hp : TT.map (d.inv.app B) ≫ v.hom.app B =
      vt.hom.app (P.obj B) ≫ Gt'.map (v.hom.app B) ≫ d'.inv.app (TX.obj B) := by
    let e := d.app B
    let e' := d'.app (TX.obj B)
    change TT.map e.inv ≫ v.hom.app B = vt.hom.app (P.obj B) ≫ Gt'.map (v.hom.app B) ≫ e'.inv
    have H : v.hom.app B ≫ e'.hom = TT.map e.hom ≫ vt.hom.app (P.obj B) ≫ Gt'.map (v.hom.app B) := hP B
    rw [← cancel_mono e'.hom, Category.assoc, H, Category.assoc, Category.assoc, Iso.inv_hom_id,
      Category.comp_id, ← TT.map_comp_assoc, Iso.inv_hom_id, TT.map_id, Category.id_comp]
  simp only [CategoryTheory.Functor.comp_obj, CategoryTheory.Functor.comp_map] at hn he hE hp ⊢
  rw [TS.map_comp, Category.assoc, reassoc_of% hn, ← F'.map_comp, hp, F'.map_comp,
    F'.map_comp, reassoc_of% (hE (P.obj B)), Gs'.map_comp, Category.assoc, reassoc_of% he]

section Projection

attribute [-instance] AlgebraicGeometry.ProEtale.ModuleRingedComparison.compactInternalHasDerivedCategory
  AlgebraicGeometry.ProEtale.ModuleRingedComparison.compactInternalDerivedCategory
  AlgebraicGeometry.ProEtale.ModuleRingedComparison.compactInternalDerivedMonoidal
  AlgebraicGeometry.ProEtale.ModuleRingedComparison.compactInternalDerivedMonoidalStruct
  CategoryTheory.Mod.instPreadditive

variable {Λ Λ' : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}} [MonObj Λ] [IsCommMonObj Λ]
  [MonObj Λ'] [IsCommMonObj Λ'] (a : Λ ⟶ Λ') [IsMonHom a]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
/-- The arithmetic exchange followed by the inverse pullback composition along a projection
intertwines the coefficient comparisons. -/
private theorem specializationConeCoefficient_along_projection
    {T S G X : Scheme.{u}} (i : S ⟶ T) (j : G ⟶ T) [WeaklyEtale j]
    {gT : T ⟶ T} {gS : S ⟶ S} {gG : G ⟶ G} [IsIso gT]
    (sqi : CommSq i gS gT i) (sqj : CommSq gG j j gT) (p : T ⟶ X) (e : gT ≫ p = p)
    (B : DerivedCategory (Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) (condensedRingObj Λ X))) :
    let K := L((p)^*⟦Λ⟧).obj B
    let B' := (L(Mod.extendScalars (coefficientMap a X))).obj B
    let K' := L((p)^*⟦Λ'⟧).obj B'
    let F := derivedConeTriangle (genUnit Λ i j)
    let F' := derivedConeTriangle (genUnit Λ' i j)
    let C := (specializationConeExtendScalars a i j).app K
    let comparison := C.hom₃ ≫ (F'.map ((derivedUpperStarExtendScalarsIso a p).hom.app B)).hom₃
    (L(Mod.extendScalars (coefficientMap a S))).map
        (FunctorialCone.exchangeAct F (genExchange Λ i j sqi sqj) K
          ((leftDerivedUpperStarCompOfEq Λ e).inv.app B)) ≫ comparison =
      (derivedUpperStarExtendScalarsIso a gS).hom.app (F.obj K).obj₃ ≫
        L((gS)^*⟦Λ'⟧).map comparison ≫
        FunctorialCone.exchangeAct F' (genExchange Λ' i j sqi sqj) K'
          ((leftDerivedUpperStarCompOfEq Λ' e).inv.app B') :=
  action_coefficient_aux (F := derivedConeTriangle (genUnit Λ i j) ⋙ Triangle.π₃)
    (F' := derivedConeTriangle (genUnit Λ' i j) ⋙ Triangle.π₃)
    (derivedUpperStarExtendScalarsIso a p) (derivedUpperStarExtendScalarsIso a gT)
    (derivedUpperStarExtendScalarsIso a gS)
    (CategoryTheory.Functor.whiskerRight (genExchange Λ i j sqi sqj) Triangle.π₃)
    (CategoryTheory.Functor.whiskerRight (genExchange Λ' i j sqi sqj) Triangle.π₃)
    (CategoryTheory.Functor.whiskerRight (specializationConeExtendScalars a i j) Triangle.π₃)
    (leftDerivedUpperStarCompOfEq Λ e) (leftDerivedUpperStarCompOfEq Λ' e)
    (specializationConeExtendScalars_mixed_hom₃ a i j sqi sqj)
    (derivedUpperStarExtendScalarsIso_hom_app_compOfEq a gT p e) B

end Projection

variable {k : Type u} [Field k] {A : Type u} [CommRing A] {ι : A →+* endStrictRing k}
  {X : Scheme.{u}} (f : X ⟶ Spec (.of A)) (h : StrictTraitGenericPointsWeaklyEtaleStatement.{u})
  {Λ Λ' : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}} [MonObj Λ] [IsCommMonObj Λ]
  [MonObj Λ'] [IsCommMonObj Λ'] (a : Λ ⟶ Λ') [IsMonHom a]

attribute [-instance] AlgebraicGeometry.ProEtale.ModuleRingedComparison.compactInternalHasDerivedCategory
  AlgebraicGeometry.ProEtale.ModuleRingedComparison.compactInternalDerivedCategory
  AlgebraicGeometry.ProEtale.ModuleRingedComparison.compactInternalDerivedMonoidal
  AlgebraicGeometry.ProEtale.ModuleRingedComparison.compactInternalDerivedMonoidalStruct
  CategoryTheory.Mod.instPreadditive in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
/-- The arithmetic action on third vertices is compatible with every coefficient change. -/
theorem chartConeCoefficient_action
    (B : DerivedCategory (Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) (condensedRingObj Λ X)))
    (σ : Gal(endGenericClosure k/endField k)) (hσ : (strictRingGalois σ).comp ι = ι) :
    (L(Mod.extendScalars (coefficientMap a (strictChartSpecial ι f)))).map
        (chartAct Λ f B σ hσ) ≫
      chartConeCoefficient f h a (strictChartPullback Λ ι f B) ≫ (chartSpecializationCone Λ' f h).functor.map
        ((derivedUpperStarExtendScalarsIso a (strictChartProjection ι f)).hom.app B) =
    (derivedUpperStarExtendScalarsIso a (strictChartSpecialGalois f σ hσ)).hom.app
        ((chartSpecializationCone Λ f h).functor.obj (strictChartPullback Λ ι f B)) ≫
      L((strictChartSpecialGalois f σ hσ)^*⟦Λ'⟧).map
        (chartConeCoefficient f h a (strictChartPullback Λ ι f B) ≫ (chartSpecializationCone Λ' f h).functor.map
          ((derivedUpperStarExtendScalarsIso a (strictChartProjection ι f)).hom.app B)) ≫
      chartAct Λ' f ((L(Mod.extendScalars (coefficientMap a X))).obj B) σ hσ := by
  let M := traitNearbyModel ι f
  let φ := traitNearbyModelGalois f σ hσ
  let i : strictChartSpecial ι f ⟶ strictChart ι f := M.i
  let j : M.generic ⟶ strictChart ι f := M.j
  have hj : WeaklyEtale j := weaklyEtale_traitNearbyModel_j h ι f
  have hg : IsIso (strictChartGalois f σ hσ) := isIso_strictChartGalois σ hσ
  have sqi : CommSq i (strictChartSpecialGalois f σ hσ) (strictChartGalois f σ hσ) i := φ.commSq_i
  have sqj : CommSq φ.generic j j (strictChartGalois f σ hσ) := φ.commSq_j
  have law := specializationConeCoefficient_along_projection a i j sqi sqj
    (strictChartProjection ι f) (strictChartGalois_projection σ hσ) B
  dsimp only [chartAct, chartConeCoefficient, chartConeCoefficientExchange, chartSpecializationCone,
    FunctorialCone.ofTriangleFunctor, chartConeTriangle, strictChartPullback, i, j, M] at law ⊢
  try dsimp only [CategoryTheory.Functor.comp_map, CategoryTheory.Functor.comp_obj, Triangle.π₃] at law
  try dsimp only [CategoryTheory.Functor.comp_map, CategoryTheory.Functor.comp_obj, Triangle.π₃]
  revert law
  generalize_unchecked composition := leftDerivedUpperStarCompOfEq Λ
    (strictChartGalois_projection (ι := ι) (f := f) σ hσ)
  generalize_unchecked composition' := leftDerivedUpperStarCompOfEq Λ'
    (strictChartGalois_projection (ι := ι) (f := f) σ hσ)
  generalize_unchecked total := derivedUpperStarExtendScalarsIso a (strictChartProjection ι f)
  generalize_unchecked special := derivedUpperStarExtendScalarsIso a (strictChartSpecialGalois f σ hσ)
  exact id (fun _ _ _ _ law => law)

variable {Λ'' : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}} [MonObj Λ''] [IsCommMonObj Λ'']
  (b : Λ' ⟶ Λ'') [IsMonHom b] (c : Λ ⟶ Λ'') [IsMonHom c] (hc : a ≫ b = c)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
/-- The coefficient comparisons of strict-chart specialization cones compose. -/
theorem chartConeCoefficient_comp
    (K : DerivedCategory (Mod (Sheaf (Scheme.ProEt.topology (strictChart ι f)) Ab.{u + 1})
      (condensedRingObj Λ (strictChart ι f)))) :
    chartConeCoefficient f h c K ≫ (chartSpecializationCone Λ'' f h).functor.map
        ((coefficientChangeCompIso a b c hc (strictChart ι f)).hom.app K) =
      (coefficientChangeCompIso a b c hc (strictChartSpecial ι f)).hom.app
          ((chartSpecializationCone Λ f h).functor.obj K) ≫
        (L(Mod.extendScalars (coefficientMap b (strictChartSpecial ι f)))).map (chartConeCoefficient f h a K) ≫
        chartConeCoefficient f h b ((L(Mod.extendScalars (coefficientMap a (strictChart ι f)))).obj K) := by
  have := weaklyEtale_traitNearbyModel_j h ι f
  exact specializationConeExtendScalars_comp_hom₃ a b c hc (traitNearbyModel ι f).i (traitNearbyModel ι f).j K

omit [MonObj Λ] [IsCommMonObj Λ] [MonObj Λ'] [IsCommMonObj Λ'] [MonObj Λ''] [IsCommMonObj Λ''] in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
/-- The coefficient comparisons satisfy the triangle, naturality, arithmetic and transitivity
requirements of a functorial specialization cone system. -/
theorem chartConeSystem_isCoefficientCompatible :
    (chartConeSystem (ι := ι) f h (fun a _ K => chartConeCoefficient f h a K)).IsCoefficientCompatible := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro Λ Λ' _ _ _ _ a _ K
    exact ⟨chartConeCoefficientTriangle f h a K, chartConeCoefficientTriangle_hom₁ f h a K,
      chartConeCoefficientTriangle_hom₂ f h a K, chartConeCoefficientTriangle_hom₃ f h a K⟩
  · intro Λ Λ' _ _ _ _ a _ K K' g
    exact chartConeCoefficient_naturality f h a K g
  · intro Λ Λ' _ _ _ _ a _ B σ hσ
    dsimp only [chartConeSystem]
    have H := chartConeCoefficient_action f h a B σ hσ
    rw [chartActTriangle_hom₃ Λ f h B σ hσ,
      chartActTriangle_hom₃ Λ' f h ((L(Mod.extendScalars (coefficientMap a X))).obj B) σ hσ]
    exact H
  · intro Λ Λ' Λ'' _ _ _ _ _ _ a _ b _ c _ hc K
    exact chartConeCoefficient_comp f h a b c hc K

end Langlands.Henniart.Laumon
