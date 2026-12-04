import Langlands.Shimura.Coefficients.HarrisEtaleDerivedSourceEvaluationRestriction
import Langlands.Shimura.Coefficients.HarrisEtaleDerivedSourceEvaluationAssociatedChange
import Langlands.Shimura.Coefficients.HarrisEtaleDerivedSourceEvaluationConstantChange

/-! # Evaluating actual Harris derived source changes -/

noncomputable section

universe u wC wK wL wM wT

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Shimura.Coefficients

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Langlands.Global
open Langlands.Sheaf Langlands.Cohomology

private theorem squareSingleRecovery
    {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
    {K : Type*} [Category* K] [Abelian K] [HasDerivedCategory K]
    {L : Type*} [Category* L] [Abelian L] [HasDerivedCategory L]
    {B : Type*} [Category* B] [Abelian B] [HasDerivedCategory B]
    (F : C ⥤ L) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (G : C ⥤ K) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (T : L ⥤ B) [T.Additive] [PreservesFiniteLimits T] [PreservesFiniteColimits T]
    (P : K ⥤ B) [P.Additive] [PreservesFiniteLimits P] [PreservesFiniteColimits P]
    (e : F ⋙ T ≅ G ⋙ P) (M : C) (q : ℤ) :
    (exactDerivedEvaluationSingleIso T q ((F.mapDerivedCategorySingleFunctor q).app M)).inv ≫
        (exactDerivedSquareIso F G T P e).hom.app
          ((DerivedCategory.singleFunctor C q).obj M) ≫
        (exactDerivedEvaluationSingleIso P q ((G.mapDerivedCategorySingleFunctor q).app M)).hom =
      (DerivedCategory.singleFunctor B q).map (e.hom.app M) := by
  rw [exactDerivedSquareIso_hom_app_single]
  simp only [exactDerivedEvaluationSingleIso, Iso.trans_inv, Iso.trans_hom,
    Functor.mapIso_inv, Functor.mapIso_hom, Iso.app_inv, Iso.app_hom, Category.assoc]
  simp only [← Functor.map_comp_assoc, Iso.inv_hom_id_app]
  erw [CategoryTheory.Functor.map_id, Category.id_comp, Iso.inv_hom_id_app_assoc,
    CategoryTheory.Functor.map_id, Category.id_comp, Iso.inv_hom_id_app, Category.comp_id]

variable {A : Type u} [Ring A] [Algebra ℚ A] [Module.Finite ℚ A]
variable {L : Type u} [Field L] [NumberField L]
variable {W : Type u} [AddCommGroup W] [Module L W] [Module.Finite L W]
variable {σ : AlgebraInvolution ℚ A} (ρ : (σ.baseChange L).AlgebraicRepresentation W)
variable (p : FinitePlace ℚ) (U : CompactOpenLevel σ.FiniteAdelicPoints) (m : ℕ)
variable (X : Scheme.{u})
variable (Y : EquivariantDiagram (harrisCongruenceGroups ρ p U m) X.Etale)
variable (hY : ∀ n, IsFiniteGeometricTorsor X (Y.action n)) (k l : ℕᵒᵖ)

attribute [local instance] etaleAssociatedSourceSystemFunctorPreservesFiniteLimits
  etaleAssociatedSourceSystemFunctorPreservesFiniteColimits

section Evaluation

variable [HasDerivedCategory.{wM}
  (Under l ⥤ Sheaf (X.smallEtaleTopology.over (Y.obj.obj k))
    (ModuleCat.{u} (HarrisCoefficientIntegers L p)))]
variable [HasDerivedCategory.{wT}
  (Sheaf (X.smallEtaleTopology.over (Y.obj.obj k))
    (ModuleCat.{u} (HarrisCoefficientIntegers L p)))]

variable [HasDerivedCategory.{wC} (EquivariantDiagram (harrisCongruenceGroups ρ p U m)
  (ModuleCat.{u} (HarrisCoefficientIntegers L p)))]
variable [HasDerivedCategory.{wK}
  (Under k ⥤ Sheaf (X.smallEtaleTopology.over (Y.obj.obj k))
    (ModuleCat.{u} (HarrisCoefficientIntegers L p)))]
variable [HasDerivedCategory.{wL}
  (Under l ⥤ Sheaf (X.smallEtaleTopology.over (Y.obj.obj l))
    (ModuleCat.{u} (HarrisCoefficientIntegers L p)))]

/-- Invariant evaluation after actual outgoing-arrow reindexing, evaluated
in the same mixed derived category. -/
def harrisEtaleDerivedReindexedTrivializationEvaluationIso
    (f : k ⟶ l) (q : ℤ) (i : Under l) :
    (harrisEtaleDerivedMixedEvaluation ρ p U m X Y k l i).obj
        ((etaleSourceReindexDerivedFunctor X Y f).obj
          (harrisEtaleDerivedLocalCoefficient ρ p U m X Y hY k q)) ≅
      (harrisEtaleDerivedMixedEvaluation ρ p U m X Y k l i).obj
        ((etaleSourceReindexDerivedFunctor X Y f).obj
          (harrisEtaleDerivedLocalConstant ρ p U m X Y k q)) :=
  (harrisEtaleDerivedMixedEvaluation ρ p U m X Y k l i).mapIso
    ((etaleSourceReindexDerivedFunctor X Y f).mapIso
      (harrisEtaleDerivedLocalCoefficientIso ρ p U m X Y hY k q))

/-- The evaluated actual derived source-change square commutes for the
original full Harris coefficient diagram. -/
@[reassoc] theorem harrisEtaleDerivedTrivializationEvaluationIso_sourceChange
    (f : k ⟶ l) (q : ℤ) (i : Under l) :
    (harrisEtaleDerivedRestrictedTrivializationEvaluationIso ρ p U m X Y hY k l f q i).hom ≫
        (harrisEtaleDerivedConstantSourceChangeEvaluationIso ρ p U m X Y k l f q i).hom =
      (harrisEtaleDerivedCoefficientSourceChangeEvaluationIso ρ p U m X Y hY k l f q i).hom ≫
        (harrisEtaleDerivedReindexedTrivializationEvaluationIso ρ p U m X Y hY k l f q i).hom := by
  change (harrisEtaleDerivedMixedEvaluation ρ p U m X Y k l i).map _ ≫
      (harrisEtaleDerivedMixedEvaluation ρ p U m X Y k l i).map _ =
    (harrisEtaleDerivedMixedEvaluation ρ p U m X Y k l i).map _ ≫
      (harrisEtaleDerivedMixedEvaluation ρ p U m X Y k l i).map _
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact congrArg ((harrisEtaleDerivedMixedEvaluation ρ p U m X Y k l i).map)
    (harrisEtaleDerivedLocalCoefficientIso_sourceChange ρ p U m X Y hY f q)

end Evaluation

section SingleDegree

attribute [local instance 2000] CommRing.toRing

variable [HasDerivedCategory.{wM}
  (Under l ⥤ Sheaf (X.smallEtaleTopology.over (Y.obj.obj k))
    (ModuleCat.{u} (HarrisCoefficientIntegers L p)))]
variable [HasDerivedCategory.{wT}
  (Sheaf (X.smallEtaleTopology.over (Y.obj.obj k))
    (ModuleCat.{u} (HarrisCoefficientIntegers L p)))]

variable [HasDerivedCategory.{wC} (EquivariantDiagram (harrisCongruenceGroups ρ p U m)
  (ModuleCat.{u} (HarrisCoefficientIntegers L p)))]
variable [HasDerivedCategory.{wK}
  (Under k ⥤ Sheaf (X.smallEtaleTopology.over (Y.obj.obj k))
    (ModuleCat.{u} (HarrisCoefficientIntegers L p)))]
variable [HasDerivedCategory.{wL}
  (Under l ⥤ Sheaf (X.smallEtaleTopology.over (Y.obj.obj l))
    (ModuleCat.{u} (HarrisCoefficientIntegers L p)))]

omit [HasDerivedCategory.{wL}
  (Under l ⥤ Sheaf (X.smallEtaleTopology.over (Y.obj.obj l))
    (ModuleCat.{u} (HarrisCoefficientIntegers L p)))] in
set_option maxHeartbeats 400000 in
/-- Evaluated reindexing recovers original invariant-section evaluation
along the genuine composite cover map f followed by i.hom. -/
@[reassoc] theorem harrisEtaleDerivedReindexedTrivializationEvaluationIso_single
    (f : k ⟶ l) (q : ℤ) (i : Under l) :
    (harrisEtaleDerivedReindexedCoefficientEvaluationIso ρ p U m X Y hY k l f q i).inv ≫
        (harrisEtaleDerivedReindexedTrivializationEvaluationIso ρ p U m X Y hY k l f q i).hom ≫
        (harrisEtaleDerivedReindexedConstantEvaluationIso ρ p U m X Y k l f q i).hom =
      (DerivedCategory.singleFunctor
        (Sheaf (X.smallEtaleTopology.over (Y.obj.obj k))
          (ModuleCat.{u} (HarrisCoefficientIntegers L p))) q).map
        (etaleAssociatedEvaluationAlong X Y (harrisCoefficientDiagram ρ p U m)
          i.right (Y.obj.map (f ≫ i.hom))) :=
  exactDerivedEvaluation_twice_single
    (sourceSliceReindex X.smallEtaleTopology
      (ModuleCat.{u} (HarrisCoefficientIntegers L p)) Y.obj f)
    ((CategoryTheory.evaluation (Under l) (Sheaf (X.smallEtaleTopology.over (Y.obj.obj k))
      (ModuleCat.{u} (HarrisCoefficientIntegers L p)))).obj i) q
    (harrisEtaleDerivedLocalCoefficientSingleIso ρ p U m X Y hY k q)
    (harrisEtaleDerivedLocalConstantSingleIso ρ p U m X Y k q)
    (harrisEtaleDerivedLocalCoefficientIso ρ p U m X Y hY k q).hom
    (harrisEtaleLocalCoefficientDiagramIso ρ p U m X Y hY k).hom
    (harrisEtaleDerivedLocalCoefficientIso_single ρ p U m X Y hY k q)
    (harrisEtaleLocalCoefficientDiagramIso_reindex_hom_app ρ p U m X Y hY f i)

end SingleDegree

end Langlands.Shimura.Coefficients
