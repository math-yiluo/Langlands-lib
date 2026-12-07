import Langlands.Correspondence.Laumon.VanishingBaseLineTwist
import Langlands.Correspondence.Laumon.SpecializationConeCoefficientTensor
import Langlands.Correspondence.Laumon.ChartConeCoefficients
import Langlands.CategoryTheory.DerivedConeTensorTwistBifunctor
import Langlands.Tactic.FunctorObjUnfold
import WeilConjectures.SixFunctors.NearbyCycles.KunnethCoefficientChange

/-!
# Coefficient change of the tensor twist of the strict-chart cones

The derived extension of scalars along a map of coefficient rings `a : Λ ⟶ Λ'` intertwines the
twists `tensorTwist` of the strict-chart cones of specialization by `W = Lπ^*(W₀|_X)` for `Λ` and
by the corresponding complex for `Λ'`, through the coefficient comparisons of the cones, of `Lπ^* B`
and of `Li^* W` (`tensorTwist_coefficient_of_eq`). The lemmas before it compare the decompositions
`Lπ^*(B ⊗ W₀|_X) ≅ Lπ^* B ⊗ W` and the tensor comparisons of the cone triangles for `Λ` and `Λ'`.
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

section Coefficient

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of (endRing k)))
  {Λ Λ' : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}} [MonObj Λ] [IsCommMonObj Λ]
  [MonObj Λ'] [IsCommMonObj Λ'] (a : Λ ⟶ Λ') [IsMonHom a]
  (W₀ : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (Spec (.of k)))
    Ab.{u + 1}) (condensedRingObj Λ (Spec (.of k)))))

/-- Coefficient change of the decomposition `Lp^*(B ⊗ W₀|_X) ≅ Lp^* B ⊗ W` on the strict chart. -/
theorem extendScalars_strictBaseLineTensor
    (B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj Λ X))) :
    (L(Mod.extendScalars (coefficientMap a (strictChart (endStrictRingHom k) f)))).map
        (Functor.Monoidal.μIso L((strictChartProjection (endStrictRingHom k) f)^*⟦Λ⟧) B
          (chartBaseLine f Λ W₀)).inv ≫
      ((derivedExtendScalarsTensorIso a (strictChart (endStrictRingHom k) f)).hom.app
          (strictChartPullback Λ (endStrictRingHom k) f B)).app (strictBaseLine f Λ W₀) ≫
      ((derivedUpperStarExtendScalarsIso a (strictChartProjection (endStrictRingHom k) f)).hom.app B ⊗ₘ
        ((derivedUpperStarExtendScalarsIso a (strictChartProjection (endStrictRingHom k) f)).hom.app
            (chartBaseLine f Λ W₀) ≫
          L((strictChartProjection (endStrictRingHom k) f)^*⟦Λ'⟧).map
            ((derivedUpperStarExtendScalarsIso a (f ≫ endTraitBase k)).hom.app W₀))) =
    (derivedUpperStarExtendScalarsIso a (strictChartProjection (endStrictRingHom k) f)).hom.app
        (B ⊗ chartBaseLine f Λ W₀) ≫
      L((strictChartProjection (endStrictRingHom k) f)^*⟦Λ'⟧).map
        (((derivedExtendScalarsTensorIso a X).hom.app B).app (chartBaseLine f Λ W₀) ≫
          (L(Mod.extendScalars (coefficientMap a X))).obj B ◁
            (derivedUpperStarExtendScalarsIso a (f ≫ endTraitBase k)).hom.app W₀) ≫
      (Functor.Monoidal.μIso L((strictChartProjection (endStrictRingHom k) f)^*⟦Λ'⟧)
        ((L(Mod.extendScalars (coefficientMap a X))).obj B)
        (chartBaseLine f Λ' (baseLineCoefficientChange a W₀))).inv := by
  have H := (comparisonCompatible_derivedUpperStarExtendScalarsIso a
      (strictChartProjection (endStrictRingHom k) f)).tensorHom B (chartBaseLine f Λ W₀)
  have h₁ := (derivedUpperStarExtendScalarsIso a
    (strictChartProjection (endStrictRingHom k) f)).inv_hom_id_app B
  have h₂ := (derivedUpperStarExtendScalarsIso a
    (strictChartProjection (endStrictRingHom k) f)).inv_hom_id_app (chartBaseLine f Λ W₀)
  have hm := L((strictChartProjection (endStrictRingHom k) f)^*⟦Λ'⟧).map_comp
    (((derivedExtendScalarsTensorIso a X).hom.app B).app (chartBaseLine f Λ W₀))
    ((L(Mod.extendScalars (coefficientMap a X))).obj B ◁
      (derivedUpperStarExtendScalarsIso a (f ≫ endTraitBase k)).hom.app W₀)
  have hn := (Functor.OplaxMonoidal.δ_natural_right
    L((strictChartProjection (endStrictRingHom k) f)^*⟦Λ'⟧)
    ((L(Mod.extendScalars (coefficientMap a X))).obj B)
    ((derivedUpperStarExtendScalarsIso a (f ≫ endTraitBase k)).hom.app W₀)).symm
  dsimp only [Functor.comp_obj, Functor.whiskeringLeft₂_obj_obj_obj_obj_obj,
    Functor.postcompose₂_obj_obj_obj_obj, curriedTensor_obj_obj] at H h₁ h₂ hm hn ⊢
  hkapply @comp_tensorHom_comp_eq_of_eq using H, h₁, h₂, hm, hn

/-- The extension of scalars of the specialization cones intertwines the cone maps of the
decompositions `Lp^*(B ⊗ W₀|_X) ≅ Lp^* B ⊗ W` for `Λ` and `Λ'`. -/
theorem extendScalars_strictBaseLineTensor_hom₃ [WeaklyEtale (traitNearbyModel (endStrictRingHom k) f).j]
    (B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj Λ X))) :
    L(Mod.extendScalars (coefficientMap a (strictChartSpecial (endStrictRingHom k) f))).map ((derivedConeTriangle (genUnit Λ (traitNearbyModel (endStrictRingHom k) f).i (traitNearbyModel (endStrictRingHom k) f).j)).map (Functor.Monoidal.μIso L((strictChartProjection (endStrictRingHom k) f)^*⟦Λ⟧) B (chartBaseLine f Λ W₀)).inv).hom₃ ≫
      ((specializationConeExtendScalars a (traitNearbyModel (endStrictRingHom k) f).i (traitNearbyModel (endStrictRingHom k) f).j).app ((strictChartPullback Λ (endStrictRingHom k) f B) ⊗ (strictBaseLine f Λ W₀))).hom₃ ≫
      ((derivedConeTriangle (genUnit Λ' (traitNearbyModel (endStrictRingHom k) f).i (traitNearbyModel (endStrictRingHom k) f).j)).map ((((derivedExtendScalarsTensorIso a (strictChart (endStrictRingHom k) f)).hom.app
          (strictChartPullback Λ (endStrictRingHom k) f B)).app (strictBaseLine f Λ W₀)) ≫
        (((derivedUpperStarExtendScalarsIso a (strictChartProjection (endStrictRingHom k) f)).hom.app B) ⊗ₘ
          ((derivedUpperStarExtendScalarsIso a (strictChartProjection (endStrictRingHom k) f)).hom.app
            (chartBaseLine f Λ W₀) ≫
          L((strictChartProjection (endStrictRingHom k) f)^*⟦Λ'⟧).map
            ((derivedUpperStarExtendScalarsIso a (f ≫ endTraitBase k)).hom.app W₀))) :
          (L(Mod.extendScalars (coefficientMap a (strictChart (endStrictRingHom k) f)))).obj (strictChartPullback Λ (endStrictRingHom k) f B ⊗ strictBaseLine f Λ W₀) ⟶
            strictChartPullback Λ' (endStrictRingHom k) f ((L(Mod.extendScalars (coefficientMap a X))).obj B) ⊗ strictBaseLine f Λ' (baseLineCoefficientChange a W₀))).hom₃ =
    (((specializationConeExtendScalars a (traitNearbyModel (endStrictRingHom k) f).i (traitNearbyModel (endStrictRingHom k) f).j).app (strictChartPullback Λ (endStrictRingHom k) f (B ⊗ chartBaseLine f Λ W₀))).hom₃ ≫
      ((derivedConeTriangle (genUnit Λ' (traitNearbyModel (endStrictRingHom k) f).i (traitNearbyModel (endStrictRingHom k) f).j)).map
        ((derivedUpperStarExtendScalarsIso a (strictChartProjection (endStrictRingHom k) f)).hom.app
        (B ⊗ chartBaseLine f Λ W₀) ≫
      L((strictChartProjection (endStrictRingHom k) f)^*⟦Λ'⟧).map
        (((derivedExtendScalarsTensorIso a X).hom.app B).app (chartBaseLine f Λ W₀) ≫
          (L(Mod.extendScalars (coefficientMap a X))).obj B ◁
            (derivedUpperStarExtendScalarsIso a (f ≫ endTraitBase k)).hom.app W₀))).hom₃) ≫
      ((derivedConeTriangle (genUnit Λ' (traitNearbyModel (endStrictRingHom k) f).i (traitNearbyModel (endStrictRingHom k) f).j)).map
        (Functor.Monoidal.μIso L((strictChartProjection (endStrictRingHom k) f)^*⟦Λ'⟧)
        ((L(Mod.extendScalars (coefficientMap a X))).obj B)
        (chartBaseLine f Λ' (baseLineCoefficientChange a W₀))).inv).hom₃ := by
  have hi := extendScalars_strictBaseLineTensor f a W₀ B
  try dsimp only [Functor.comp_obj, Functor.whiskeringLeft₂_obj_obj_obj_obj_obj,
    Functor.postcompose₂_obj_obj_obj_obj, curriedTensor_obj_obj] at hi ⊢
  show _ = _
  hkapply @map_hom₃_comp_app_hom₃_comp_eq using hi

set_option maxHeartbeats 1000000 in
/-- The extension of scalars of the specialization cones intertwines the tensor comparisons
`chartConeTensorHom` for `Λ` and `Λ'` at `(Lp^* B, W)`, through the coefficient comparisons of
`Lp^* B` and `W`. -/
theorem extendScalars_chartConeTensorHom_hom₃ [WeaklyEtale (traitNearbyModel (endStrictRingHom k) f).j]
    (B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj Λ X))) :
    ((derivedExtendScalarsTensorIso a (strictChartSpecial (endStrictRingHom k) f)).hom.app
        ((derivedConeTriangle (genUnit Λ (traitNearbyModel (endStrictRingHom k) f).i (traitNearbyModel (endStrictRingHom k) f).j)).obj (strictChartPullback Λ (endStrictRingHom k) f B)).obj₃).app (L(((traitNearbyModel (endStrictRingHom k) f).i)^*⟦Λ⟧).obj (strictBaseLine f Λ W₀)) ≫
      ((((specializationConeExtendScalars a (traitNearbyModel (endStrictRingHom k) f).i (traitNearbyModel (endStrictRingHom k) f).j).app (strictChartPullback Λ (endStrictRingHom k) f B)).hom₃ ≫ ((derivedConeTriangle (genUnit Λ' (traitNearbyModel (endStrictRingHom k) f).i (traitNearbyModel (endStrictRingHom k) f).j)).map ((derivedUpperStarExtendScalarsIso a (strictChartProjection (endStrictRingHom k) f)).hom.app B)).hom₃) ⊗ₘ
        ((derivedUpperStarExtendScalarsIso a (traitNearbyModel (endStrictRingHom k) f).i).hom.app (strictBaseLine f Λ W₀) ≫
          L(((traitNearbyModel (endStrictRingHom k) f).i)^*⟦Λ'⟧).map ((derivedUpperStarExtendScalarsIso a (strictChartProjection (endStrictRingHom k) f)).hom.app
            (chartBaseLine f Λ W₀) ≫
          L((strictChartProjection (endStrictRingHom k) f)^*⟦Λ'⟧).map
            ((derivedUpperStarExtendScalarsIso a (f ≫ endTraitBase k)).hom.app W₀)))) ≫
      (((chartConeTensorHom Λ' (ι := endStrictRingHom k) f).app (strictChartPullback Λ' (endStrictRingHom k) f ((L(Mod.extendScalars (coefficientMap a X))).obj B))).app (strictBaseLine f Λ' (baseLineCoefficientChange a W₀))).hom₃ =
    L(Mod.extendScalars (coefficientMap a (strictChartSpecial (endStrictRingHom k) f))).map (((chartConeTensorHom Λ (ι := endStrictRingHom k) f).app (strictChartPullback Λ (endStrictRingHom k) f B)).app (strictBaseLine f Λ W₀)).hom₃ ≫
      ((specializationConeExtendScalars a (traitNearbyModel (endStrictRingHom k) f).i (traitNearbyModel (endStrictRingHom k) f).j).app ((strictChartPullback Λ (endStrictRingHom k) f B) ⊗ (strictBaseLine f Λ W₀))).hom₃ ≫
      ((derivedConeTriangle (genUnit Λ' (traitNearbyModel (endStrictRingHom k) f).i (traitNearbyModel (endStrictRingHom k) f).j)).map ((((derivedExtendScalarsTensorIso a (strictChart (endStrictRingHom k) f)).hom.app
          (strictChartPullback Λ (endStrictRingHom k) f B)).app (strictBaseLine f Λ W₀)) ≫
        (((derivedUpperStarExtendScalarsIso a (strictChartProjection (endStrictRingHom k) f)).hom.app B) ⊗ₘ
          ((derivedUpperStarExtendScalarsIso a (strictChartProjection (endStrictRingHom k) f)).hom.app
            (chartBaseLine f Λ W₀) ≫
          L((strictChartProjection (endStrictRingHom k) f)^*⟦Λ'⟧).map
            ((derivedUpperStarExtendScalarsIso a (f ≫ endTraitBase k)).hom.app W₀))) :
          (L(Mod.extendScalars (coefficientMap a (strictChart (endStrictRingHom k) f)))).obj (strictChartPullback Λ (endStrictRingHom k) f B ⊗ strictBaseLine f Λ W₀) ⟶
            strictChartPullback Λ' (endStrictRingHom k) f ((L(Mod.extendScalars (coefficientMap a X))).obj B) ⊗ strictBaseLine f Λ' (baseLineCoefficientChange a W₀))).hom₃ := by
  have hM := specializationConeExtendScalars_tensor_hom₃ a (traitNearbyModel (endStrictRingHom k) f).i (traitNearbyModel (endStrictRingHom k) f).j (strictChartPullback Λ (endStrictRingHom k) f B) (strictBaseLine f Λ W₀)
  have hN := tensorComparison_hom₃_naturality (chartConeTensorHom Λ' (ι := endStrictRingHom k) f)
    ((derivedUpperStarExtendScalarsIso a (strictChartProjection (endStrictRingHom k) f)).hom.app B) ((derivedUpperStarExtendScalarsIso a (strictChartProjection (endStrictRingHom k) f)).hom.app
            (chartBaseLine f Λ W₀) ≫
          L((strictChartProjection (endStrictRingHom k) f)^*⟦Λ'⟧).map
            ((derivedUpperStarExtendScalarsIso a (f ≫ endTraitBase k)).hom.app W₀))
  have ht := (congrArg TriangleMorphism.hom₃ ((derivedConeTriangle (genUnit Λ' (traitNearbyModel (endStrictRingHom k) f).i (traitNearbyModel (endStrictRingHom k) f).j)).map_comp (((derivedExtendScalarsTensorIso a (strictChart (endStrictRingHom k) f)).hom.app
          (strictChartPullback Λ (endStrictRingHom k) f B)).app (strictBaseLine f Λ W₀))
    (((derivedUpperStarExtendScalarsIso a (strictChartProjection (endStrictRingHom k) f)).hom.app B) ⊗ₘ ((derivedUpperStarExtendScalarsIso a (strictChartProjection (endStrictRingHom k) f)).hom.app
            (chartBaseLine f Λ W₀) ≫
          L((strictChartProjection (endStrictRingHom k) f)^*⟦Λ'⟧).map
            ((derivedUpperStarExtendScalarsIso a (f ≫ endTraitBase k)).hom.app W₀)) :
          (L(Mod.extendScalars (coefficientMap a (strictChart (endStrictRingHom k) f)))).obj (strictChartPullback Λ (endStrictRingHom k) f B) ⊗ (L(Mod.extendScalars (coefficientMap a (strictChart (endStrictRingHom k) f)))).obj (strictBaseLine f Λ W₀) ⟶
            strictChartPullback Λ' (endStrictRingHom k) f ((L(Mod.extendScalars (coefficientMap a X))).obj B) ⊗ strictBaseLine f Λ' (baseLineCoefficientChange a W₀))))
    |>.trans (Pretriangulated.comp_hom₃ _ _)
  dsimp only [Functor.comp_obj, Functor.whiskeringLeft₂_obj_obj_obj_obj_obj,
    Functor.postcompose₂_obj_obj_obj_obj, curriedTensor_obj_obj] at hM hN ht ⊢
  delta chartConeTensorHom at hN ⊢
  unfold_functor_obj at hM hN ht ⊢
  hkapply @comp_tensorHom_comp_comp_eq using hM, hN, ht

set_option maxHeartbeats 1000000 in
/-- **Coefficient change of the tensor twist.** For dualizable `W` and `W'` on the strict chart
and maps `a₁`, `a₀` on the cones of `Lp^* B` and `Lp^*(B ⊗ W₀|_X)` given by the extension of
scalars of the specialization cones followed by the cone maps of the coefficient comparisons, the
extension of scalars of the twist `tensorTwist` for `Λ`, followed by the tensor comparison of the
extension of scalars and by the transported map of `a₁` tensored with the coefficient comparison of
`Li^* W`, equals the transported map of `a₀` followed by the twist for `Λ'`. -/
theorem tensorTwist_coefficient_of_eq (h : StrictTraitGenericPointsWeaklyEtaleStatement.{u})
    (hW : IsDualizable (strictBaseLine f Λ W₀))
    (hW' : IsDualizable (strictBaseLine f Λ' (baseLineCoefficientChange a W₀)))
    (B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj Λ X)))
    [WeaklyEtale (traitNearbyModel (endStrictRingHom k) f).j]
    {a₁ : ((L(Mod.extendScalars (coefficientMap a (strictChartSpecial (endStrictRingHom k) f)))).mapTriangle.obj
        ((chartSpecializationCone Λ f h).triangle
          (strictChartPullback Λ (endStrictRingHom k) f B))).obj₃ ⟶
      ((chartSpecializationCone Λ' f h).triangle
        (strictChartPullback Λ' (endStrictRingHom k) f
          ((L(Mod.extendScalars (coefficientMap a X))).obj B))).obj₃}
    {a₀ : ((L(Mod.extendScalars (coefficientMap a (strictChartSpecial (endStrictRingHom k) f)))).mapTriangle.obj
        ((chartSpecializationCone Λ f h).triangle
          (strictChartPullback Λ (endStrictRingHom k) f (B ⊗ chartBaseLine f Λ W₀)))).obj₃ ⟶
      ((chartSpecializationCone Λ' f h).triangle
        (strictChartPullback Λ' (endStrictRingHom k) f
          ((L(Mod.extendScalars (coefficientMap a X))).obj B ⊗
            chartBaseLine f Λ' (baseLineCoefficientChange a W₀)))).obj₃}
    (ha : a₁ = ((specializationConeExtendScalars a (traitNearbyModel (endStrictRingHom k) f).i
          (traitNearbyModel (endStrictRingHom k) f).j).app
          (strictChartPullback Λ (endStrictRingHom k) f B)).hom₃ ≫
        ((derivedConeTriangle (genUnit Λ' (traitNearbyModel (endStrictRingHom k) f).i
          (traitNearbyModel (endStrictRingHom k) f).j)).map
          ((derivedUpperStarExtendScalarsIso a
            (strictChartProjection (endStrictRingHom k) f)).hom.app B)).hom₃)
    (ha₀ : a₀ = ((specializationConeExtendScalars a (traitNearbyModel (endStrictRingHom k) f).i
          (traitNearbyModel (endStrictRingHom k) f).j).app
          (strictChartPullback Λ (endStrictRingHom k) f (B ⊗ chartBaseLine f Λ W₀))).hom₃ ≫
        ((derivedConeTriangle (genUnit Λ' (traitNearbyModel (endStrictRingHom k) f).i
          (traitNearbyModel (endStrictRingHom k) f).j)).map
          ((derivedUpperStarExtendScalarsIso a (strictChartProjection (endStrictRingHom k) f)).hom.app
            (B ⊗ chartBaseLine f Λ W₀) ≫
          L((strictChartProjection (endStrictRingHom k) f)^*⟦Λ'⟧).map
            (((derivedExtendScalarsTensorIso a X).hom.app B).app (chartBaseLine f Λ W₀) ≫
              (L(Mod.extendScalars (coefficientMap a X))).obj B ◁
                (derivedUpperStarExtendScalarsIso a (f ≫ endTraitBase k)).hom.app W₀))).hom₃) :
    L(Mod.extendScalars (coefficientMap a (strictChartSpecial (endStrictRingHom k) f))).map
        (tensorTwist (chartConeTriangleπ₁Iso Λ f) (chartConeTriangleπ₂Iso Λ f h)
          (chartConeTriangle_mor₁ Λ f h) (chartVanishingTriangle_distinguished Λ f)
          (chartConeTensorHom Λ (ι := endStrictRingHom k) f)
          (strictChartPullback Λ (endStrictRingHom k) f B) (strictBaseLine f Λ W₀)
          (Functor.Monoidal.μIso L((strictChartProjection (endStrictRingHom k) f)^*⟦Λ⟧) B
            (chartBaseLine f Λ W₀)).inv) ≫
        ((derivedExtendScalarsTensorIso a (strictChartSpecial (endStrictRingHom k) f)).hom.app
            (vanishingCycles Λ (ι := endStrictRingHom k) f B)).app
          (L(((traitNearbyModel (endStrictRingHom k) f).i)^*⟦Λ⟧).obj (strictBaseLine f Λ W₀)) ≫
        ((chartSpecializationCone Λ f h).transportHom
            (chartVanishingTriangle_distinguished Λ (ι := endStrictRingHom k) f)
            (chartSpecializationCone Λ' f h)
            (chartVanishingTriangle_distinguished Λ' (ι := endStrictRingHom k) f)
            L(Mod.extendScalars (coefficientMap a (strictChartSpecial (endStrictRingHom k) f))) a₁ ⊗ₘ
          ((derivedUpperStarExtendScalarsIso a (traitNearbyModel (endStrictRingHom k) f).i).hom.app
              (strictBaseLine f Λ W₀) ≫
            L(((traitNearbyModel (endStrictRingHom k) f).i)^*⟦Λ'⟧).map
              ((derivedUpperStarExtendScalarsIso a
                  (strictChartProjection (endStrictRingHom k) f)).hom.app (chartBaseLine f Λ W₀) ≫
                L((strictChartProjection (endStrictRingHom k) f)^*⟦Λ'⟧).map
                  ((derivedUpperStarExtendScalarsIso a (f ≫ endTraitBase k)).hom.app W₀)))) =
      (chartSpecializationCone Λ f h).transportHom
          (chartVanishingTriangle_distinguished Λ (ι := endStrictRingHom k) f)
          (chartSpecializationCone Λ' f h)
          (chartVanishingTriangle_distinguished Λ' (ι := endStrictRingHom k) f)
          L(Mod.extendScalars (coefficientMap a (strictChartSpecial (endStrictRingHom k) f))) a₀ ≫
        tensorTwist (chartConeTriangleπ₁Iso Λ' f) (chartConeTriangleπ₂Iso Λ' f h)
          (chartConeTriangle_mor₁ Λ' f h) (chartVanishingTriangle_distinguished Λ' f)
          (chartConeTensorHom Λ' (ι := endStrictRingHom k) f)
          (strictChartPullback Λ' (endStrictRingHom k) f
            ((L(Mod.extendScalars (coefficientMap a X))).obj B))
          (strictBaseLine f Λ' (baseLineCoefficientChange a W₀))
          (Functor.Monoidal.μIso L((strictChartProjection (endStrictRingHom k) f)^*⟦Λ'⟧)
            ((L(Mod.extendScalars (coefficientMap a X))).obj B)
            (chartBaseLine f Λ' (baseLineCoefficientChange a W₀))).inv := by
  subst ha ha₀
  hkapply @tensorTwist_coefficient_tensorIso using
    extendScalars_strictBaseLineTensor_hom₃ f a W₀ B,
    extendScalars_chartConeTensorHom_hom₃ f a W₀ B,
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
            (strictChartPullback Λ (endStrictRingHom k) f B)),
    isIso_tensorComparison_hom₃ (chartConeTriangleπ₁Iso Λ' f)
      (chartConeTriangleπ₂Iso Λ' f h) (chartConeTensorHom Λ' (ι := endStrictRingHom k) f)
      (strictChartPullback Λ' (endStrictRingHom k) f
        ((L(Mod.extendScalars (coefficientMap a X))).obj B))
      (strictBaseLine f Λ' (baseLineCoefficientChange a W₀))
      (Functor.Monoidal.μIso L(((traitNearbyModel (endStrictRingHom k) f).i)^*⟦Λ'⟧)
        (strictChartPullback Λ' (endStrictRingHom k) f
          ((L(Mod.extendScalars (coefficientMap a X))).obj B))
        (strictBaseLine f Λ' (baseLineCoefficientChange a W₀)))
      ((traitNearbyModel (endStrictRingHom k) f).nearbyCyclesTwistIso Λ' hW' (Iso.refl _)
        (strictChartPullback Λ' (endStrictRingHom k) f
          ((L(Mod.extendScalars (coefficientMap a X))).obj B))).symm
      (by kexact chartConeTensorHom_hom₁ Λ' (ι := endStrictRingHom k) f
            (strictChartPullback Λ' (endStrictRingHom k) f
              ((L(Mod.extendScalars (coefficientMap a X))).obj B))
            (strictBaseLine f Λ' (baseLineCoefficientChange a W₀)))
      (by kexact chartConeTensorHom_hom₂_eq f Λ' h hW'
            (strictChartPullback Λ' (endStrictRingHom k) f
              ((L(Mod.extendScalars (coefficientMap a X))).obj B)))

end Coefficient

end Langlands.Henniart.Laumon
