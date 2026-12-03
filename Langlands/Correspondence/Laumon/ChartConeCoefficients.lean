import Langlands.Tactic.GeneralizeUnchecked
import Langlands.Correspondence.Laumon.ChartConeActionLaws
import Langlands.Correspondence.Laumon.SpecializationConeExtendScalars

/-!
# The coefficient comparison on the specialization cones of a strict chart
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

attribute [-instance] AlgebraicGeometry.ProEtale.ModuleRingedComparison.compactInternalHasDerivedCategory
  AlgebraicGeometry.ProEtale.ModuleRingedComparison.compactInternalDerivedCategory
  AlgebraicGeometry.ProEtale.ModuleRingedComparison.compactInternalDerivedMonoidal
  AlgebraicGeometry.ProEtale.ModuleRingedComparison.compactInternalDerivedMonoidalStruct
  CategoryTheory.Mod.instPreadditive in
private def nearbyCoefficientAlong
    {Λ Λ' : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}} [MonObj Λ] [IsCommMonObj Λ]
    [MonObj Λ'] [IsCommMonObj Λ'] (a : Λ ⟶ Λ') [IsMonHom a]
    {T S G U : Scheme.{u}} (i : S ⟶ T) (j : G ⟶ T) (ε : G ⟶ U)
    (K : DerivedCategory (Mod (Sheaf (Scheme.ProEt.topology U) Ab.{u + 1}) (condensedRingObj Λ U))) :=
  (derivedUpperStarExtendScalarsIso a i).hom.app (R((j)_*⟦Λ⟧).obj (L((ε)^*⟦Λ⟧).obj K)) ≫
    L((i)^*⟦Λ'⟧).map ((derivedUpperStarExtendScalarsPushHom a j).app (L((ε)^*⟦Λ⟧).obj K)) ≫
    L((i)^*⟦Λ'⟧).map (R((j)_*⟦Λ'⟧).map ((derivedUpperStarExtendScalarsIso a ε).hom.app K))

private theorem nearbyCoefficientAlong_congr
    {Λ Λ' : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}} [MonObj Λ] [IsCommMonObj Λ]
    [MonObj Λ'] [IsCommMonObj Λ'] (a : Λ ⟶ Λ') [IsMonHom a]
    {T S G U U' : Scheme.{u}} (i : S ⟶ T) (j : G ⟶ T) {ε : G ⟶ U} {ε' : G ⟶ U'}
    (e : U = U') (he : HEq ε ε')
    {K : DerivedCategory (Mod (Sheaf (Scheme.ProEt.topology U) Ab.{u + 1}) (condensedRingObj Λ U))}
    {K' : DerivedCategory (Mod (Sheaf (Scheme.ProEt.topology U') Ab.{u + 1}) (condensedRingObj Λ U'))}
    (hK : HEq K K') : HEq (nearbyCoefficientAlong a i j ε K) (nearbyCoefficientAlong a i j ε' K') := by
  subst U'
  cases he
  cases hK
  rfl

attribute [-instance] AlgebraicGeometry.ProEtale.ModuleRingedComparison.compactInternalHasDerivedCategory
  AlgebraicGeometry.ProEtale.ModuleRingedComparison.compactInternalDerivedCategory
  AlgebraicGeometry.ProEtale.ModuleRingedComparison.compactInternalDerivedMonoidal
  AlgebraicGeometry.ProEtale.ModuleRingedComparison.compactInternalDerivedMonoidalStruct
  CategoryTheory.Mod.instPreadditive in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem coneCoefficient_second_vertex
    {Λ Λ' : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}} [MonObj Λ] [IsCommMonObj Λ]
    [MonObj Λ'] [IsCommMonObj Λ'] (a : Λ ⟶ Λ') [IsMonHom a]
    {T S G : Scheme.{u}} (i : S ⟶ T) (j : G ⟶ T) [WeaklyEtale j]
    (K : DerivedCategory (Mod (Sheaf (Scheme.ProEt.topology T) Ab.{u + 1}) (condensedRingObj Λ T))) :
    (L(Mod.extendScalars (coefficientMap a S))).map
        ((unitConeπ₂Iso (upperStarLowerStarAdjunction Λ j)
          (asIso ((i)^*⟦Λ⟧).leftDerivedFunctorCounit)
          (asIso ((j)^*⟦Λ⟧).leftDerivedFunctorCounit)).inv.app K) ≫
      ((specializationConeExtendScalars a i j).app K).hom₂ ≫
      (unitConeπ₂Iso (upperStarLowerStarAdjunction Λ' j)
        (asIso ((i)^*⟦Λ'⟧).leftDerivedFunctorCounit)
        (asIso ((j)^*⟦Λ'⟧).leftDerivedFunctorCounit)).hom.app
          ((L(Mod.extendScalars (coefficientMap a T))).obj K) =
    nearbyCoefficientAlong a i j j K := by
  refine (specializationConeExtendScalars_hom₂ a i j K).trans ?_
  exact congrArg ((derivedUpperStarExtendScalarsIso a i).hom.app
    (R((j)_*⟦Λ⟧).obj (L((j)^*⟦Λ⟧).obj K)) ≫ ·) (L((i)^*⟦Λ'⟧).map_comp _ _)

variable {k : Type u} [Field k] {A : Type u} [CommRing A] {ι : A →+* endStrictRing k}
  {X : Scheme.{u}} (f : X ⟶ Spec (.of A)) (h : StrictTraitGenericPointsWeaklyEtaleStatement.{u})
  {Λ Λ' : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}} [MonObj Λ] [IsCommMonObj Λ]
  [MonObj Λ'] [IsCommMonObj Λ'] (a : Λ ⟶ Λ') [IsMonHom a]

variable (K : DerivedCategory (Mod (Sheaf (Scheme.ProEt.topology (strictChart ι f)) Ab.{u + 1})
  (condensedRingObj Λ (strictChart ι f))))

/-- The extension-of-scalars morphism of the derived unit cone triangles on the chart. -/
abbrev chartConeCoefficientExchange :=
  haveI := weaklyEtale_traitNearbyModel_j h ι f
  specializationConeExtendScalars a (traitNearbyModel ι f).i (traitNearbyModel ι f).j

/-- The coefficient comparison of the functorial specialization cones on the chart. -/
def chartConeCoefficient := ((chartConeCoefficientExchange f h a).app K).hom₃

private def chartSpecializationConeTriangleIso (R : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1})
    [MonObj R] [IsCommMonObj R]
    (P : DerivedCategory (Mod (Sheaf (Scheme.ProEt.topology (strictChart ι f)) Ab.{u + 1})
      (condensedRingObj R (strictChart ι f)))) :
    (chartSpecializationCone R f h).triangle P ≅ (chartConeTriangle R f).obj P :=
  FunctorialCone.ofTriangleFunctorTriangleIso (chartConeTriangle R f) (chartConeTriangleπ₁Iso R f)
    (chartConeTriangleπ₂Iso R f h) (chartConeTriangle_mor₁ R f h) (chartConeTriangle_distinguished R f) P

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
/-- A morphism from the derived coefficient extension of the specialization triangle to the
specialization triangle of the derived coefficient extension. -/
def chartConeCoefficientTriangle :
    (L(Mod.extendScalars (coefficientMap a (strictChartSpecial ι f)))).mapTriangle.obj
        ((chartSpecializationCone Λ f h).triangle K) ⟶
      (chartSpecializationCone Λ' f h).triangle
        ((L(Mod.extendScalars (coefficientMap a (strictChart ι f)))).obj K) :=
  (L(Mod.extendScalars (coefficientMap a (strictChartSpecial ι f)))).mapTriangle.map
      (chartSpecializationConeTriangleIso f h Λ K).hom ≫
    (chartConeCoefficientExchange f h a).app K ≫
    (chartSpecializationConeTriangleIso f h Λ' ((L(Mod.extendScalars (coefficientMap a (strictChart ι f)))).obj K)).inv

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
/-- The first vertex of the comparison is the pullback comparison with coefficient change. -/
theorem chartConeCoefficientTriangle_hom₁ :
    (chartConeCoefficientTriangle f h a K).hom₁ =
      (derivedUpperStarExtendScalarsIso a (traitNearbyModel ι f).i).hom.app K := by
  have := weaklyEtale_traitNearbyModel_j h ι f
  exact specializationConeExtendScalars_hom₁ a (traitNearbyModel ι f).i (traitNearbyModel ι f).j K

attribute [-instance] AlgebraicGeometry.ProEtale.ModuleRingedComparison.compactInternalHasDerivedCategory
  AlgebraicGeometry.ProEtale.ModuleRingedComparison.compactInternalDerivedCategory
  AlgebraicGeometry.ProEtale.ModuleRingedComparison.compactInternalDerivedMonoidal
  AlgebraicGeometry.ProEtale.ModuleRingedComparison.compactInternalDerivedMonoidalStruct
  CategoryTheory.Mod.instPreadditive in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem chartConeCoefficientTriangle_hom₂_normalization :
    haveI := weaklyEtale_traitNearbyModel_j h ι f
    (chartConeCoefficientTriangle f h a K).hom₂ =
      (L(Mod.extendScalars (coefficientMap a (strictChartSpecial ι f)))).map
        ((unitConeπ₂Iso (upperStarLowerStarAdjunction Λ (traitNearbyModel ι f).j)
          (asIso (((traitNearbyModel ι f).i)^*⟦Λ⟧).leftDerivedFunctorCounit)
          (asIso (((traitNearbyModel ι f).j)^*⟦Λ⟧).leftDerivedFunctorCounit)).inv.app K) ≫
      ((specializationConeExtendScalars a (traitNearbyModel ι f).i (traitNearbyModel ι f).j).app K).hom₂ ≫
      (unitConeπ₂Iso (upperStarLowerStarAdjunction Λ' (traitNearbyModel ι f).j)
        (asIso (((traitNearbyModel ι f).i)^*⟦Λ'⟧).leftDerivedFunctorCounit)
        (asIso (((traitNearbyModel ι f).j)^*⟦Λ'⟧).leftDerivedFunctorCounit)).hom.app
          ((L(Mod.extendScalars (coefficientMap a (traitNearbyModel ι f).total))).obj K) := rfl

attribute [-instance] AlgebraicGeometry.ProEtale.ModuleRingedComparison.compactInternalHasDerivedCategory
  AlgebraicGeometry.ProEtale.ModuleRingedComparison.compactInternalDerivedCategory
  AlgebraicGeometry.ProEtale.ModuleRingedComparison.compactInternalDerivedMonoidal
  AlgebraicGeometry.ProEtale.ModuleRingedComparison.compactInternalDerivedMonoidalStruct
  CategoryTheory.Mod.instPreadditive in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000 in
private theorem chartNearbyCyclesCoefficientMap_normalization :
    nearbyCoefficientAlong a (traitNearbyModel ι f).i (traitNearbyModel ι f).j (traitNearbyModel ι f).j K =
      chartNearbyCyclesCoefficientMap f a K := by
  have et : (traitNearbyModel ι f).total = strictChart ι f := rfl
  have hej : HEq (traitNearbyModel ι f).j (traitNearbyModel ι f).ε := HEq.rfl
  refine (eq_of_heq (nearbyCoefficientAlong_congr a (traitNearbyModel ι f).i (traitNearbyModel ι f).j
    et hej (K := K) (K' := K) HEq.rfl)).trans ?_
  delta nearbyCoefficientAlong chartNearbyCyclesCoefficientMap
  generalize_unchecked special := derivedUpperStarExtendScalarsIso a (traitNearbyModel ι f).i
  generalize_unchecked push := derivedUpperStarExtendScalarsPushHom a (traitNearbyModel ι f).j
  generalize_unchecked generic := derivedUpperStarExtendScalarsIso a (traitNearbyModel ι f).ε
  exact id (fun _ _ _ => rfl)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
/-- The second vertex of the comparison is the coefficient comparison of nearby cycles. -/
theorem chartConeCoefficientTriangle_hom₂ :
    (chartConeCoefficientTriangle f h a K).hom₂ = chartNearbyCyclesCoefficientMap f a K := by
  have := weaklyEtale_traitNearbyModel_j h ι f
  exact (chartConeCoefficientTriangle_hom₂_normalization f h a K).trans
    ((coneCoefficient_second_vertex a (traitNearbyModel ι f).i (traitNearbyModel ι f).j K).trans
      (chartNearbyCyclesCoefficientMap_normalization f a K))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
/-- The coefficient comparison on the specialization cones is the third vertex of the
coefficient comparison on triangles. -/
theorem chartConeCoefficientTriangle_hom₃ :
    (chartConeCoefficientTriangle f h a K).hom₃ = chartConeCoefficient f h a K := by
  change (L(Mod.extendScalars (coefficientMap a (strictChartSpecial ι f)))).map (𝟙 _) ≫
    chartConeCoefficient f h a K ≫ 𝟙 _ = _
  simp only [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
/-- Naturality of the coefficient comparison in complexes on the chart. -/
theorem chartConeCoefficient_naturality
    {P : DerivedCategory (Mod (Sheaf (Scheme.ProEt.topology (strictChart ι f)) Ab.{u + 1})
      (condensedRingObj Λ (strictChart ι f)))} (g : K ⟶ P) :
    (L(Mod.extendScalars (coefficientMap a (strictChartSpecial ι f)))).map
        ((chartSpecializationCone Λ f h).functor.map g) ≫ chartConeCoefficient f h a P =
      chartConeCoefficient f h a K ≫ (chartSpecializationCone Λ' f h).functor.map
        ((L(Mod.extendScalars (coefficientMap a (strictChart ι f)))).map g) :=
  congrArg TriangleMorphism.hom₃ ((chartConeCoefficientExchange f h a).naturality g)

end Langlands.Henniart.Laumon
