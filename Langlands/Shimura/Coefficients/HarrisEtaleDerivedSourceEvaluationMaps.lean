import Langlands.Cohomology.ExactDerivedEvaluation
import Langlands.Shimura.Coefficients.HarrisEtaleDerivedSourceChange

/-! # Evaluated Harris source-change maps -/

noncomputable section

universe u wC wK wL wM wT

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Shimura.Coefficients

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Langlands.Global
open Langlands.Sheaf Langlands.Cohomology

/-- The canonical endpoint comparisons recover the ordinary component
of an exact derived square in a single cochain degree. -/
theorem exactDerivedSquareIso_conjugation_single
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

/-- Evaluating the conjugation equation for an exact derived square recovers
the evaluated ordinary component in the same cochain degree. -/
theorem exactDerivedSquareIso_evaluation_single
    {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
    {K : Type*} [Category* K] [Abelian K] [HasDerivedCategory K]
    {L : Type*} [Category* L] [Abelian L] [HasDerivedCategory L]
    {B : Type*} [Category* B] [Abelian B] [HasDerivedCategory B]
    {D : Type*} [Category* D] [Abelian D] [HasDerivedCategory D]
    (F : C ⥤ L) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (G : C ⥤ K) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (T : L ⥤ B) [T.Additive] [PreservesFiniteLimits T] [PreservesFiniteColimits T]
    (P : K ⥤ B) [P.Additive] [PreservesFiniteLimits P] [PreservesFiniteColimits P]
    (e : F ⋙ T ≅ G ⋙ P)
    (E : B ⥤ D) [E.Additive] [PreservesFiniteLimits E] [PreservesFiniteColimits E]
    (M : C) (q : ℤ) :
    (exactDerivedEvaluationSingleIso E q
        (exactDerivedEvaluationSingleIso T q ((F.mapDerivedCategorySingleFunctor q).app M))).inv ≫
      E.mapDerivedCategory.map ((exactDerivedSquareIso F G T P e).hom.app
        ((DerivedCategory.singleFunctor C q).obj M)) ≫
      (exactDerivedEvaluationSingleIso E q
        (exactDerivedEvaluationSingleIso P q ((G.mapDerivedCategorySingleFunctor q).app M))).hom =
      (DerivedCategory.singleFunctor D q).map (E.map (e.hom.app M)) :=
  exactDerivedEvaluation_single E q _ _ _ _ (exactDerivedSquareIso_conjugation_single F G T P e M q)

/-- If the evaluated ordinary map has a specified form, the single-degree
comparison recovers that map. -/
theorem exactDerivedEvaluation_single_of_map_eq
    {B : Type*} [Category* B] [Abelian B] [HasDerivedCategory B]
    {T : Type*} [Category* T] [Abelian T] [HasDerivedCategory T]
    (E : B ⥤ T) [E.Additive] [PreservesFiniteLimits E] [PreservesFiniteColimits E]
    (q : ℤ) {K L : DerivedCategory B} {X Y : B}
    (s : K ≅ (DerivedCategory.singleFunctor B q).obj X)
    (t : L ≅ (DerivedCategory.singleFunctor B q).obj Y)
    (g : K ⟶ L) (h : X ⟶ Y)
    (hg : s.inv ≫ g ≫ t.hom = (DerivedCategory.singleFunctor B q).map h)
    {j : E.obj X ⟶ E.obj Y} (hj : E.map h = j) :
    (exactDerivedEvaluationSingleIso E q s).inv ≫ E.mapDerivedCategory.map g ≫
      (exactDerivedEvaluationSingleIso E q t).hom = (DerivedCategory.singleFunctor T q).map j :=
  (exactDerivedEvaluation_single E q s t g h hg).trans
    (congrArg (DerivedCategory.singleFunctor T q).map hj)

/-- Two exact derived functors transport a single-degree recovery equation.
The ordinary component identifies the resulting composite map. -/
theorem exactDerivedEvaluation_twice_single
    {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A]
    {B : Type*} [Category* B] [Abelian B] [HasDerivedCategory B]
    {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
    (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (E : B ⥤ C) [E.Additive] [PreservesFiniteLimits E] [PreservesFiniteColimits E]
    (q : ℤ) {K L : DerivedCategory A} {X Y : A}
    (s : K ≅ (DerivedCategory.singleFunctor A q).obj X)
    (t : L ≅ (DerivedCategory.singleFunctor A q).obj Y)
    (g : K ⟶ L) (h : X ⟶ Y)
    (hg : s.inv ≫ g ≫ t.hom = (DerivedCategory.singleFunctor A q).map h)
    {j : E.obj (F.obj X) ⟶ E.obj (F.obj Y)} (hj : E.map (F.map h) = j) :
    (exactDerivedEvaluationSingleIso E q (exactDerivedEvaluationSingleIso F q s)).inv ≫
      E.mapDerivedCategory.map (F.mapDerivedCategory.map g) ≫
      (exactDerivedEvaluationSingleIso E q (exactDerivedEvaluationSingleIso F q t)).hom =
      (DerivedCategory.singleFunctor C q).map j :=
  exactDerivedEvaluation_single_of_map_eq E q _ _ _ _
    (exactDerivedEvaluation_single F q s t g h hg) hj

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

variable [HasDerivedCategory.{wM}
  (Under l ⥤ Sheaf (X.smallEtaleTopology.over (Y.obj.obj k))
    (ModuleCat.{u} (HarrisCoefficientIntegers L p)))]
variable [HasDerivedCategory.{wT}
  (Sheaf (X.smallEtaleTopology.over (Y.obj.obj k))
    (ModuleCat.{u} (HarrisCoefficientIntegers L p)))]

/-- Evaluate the mixed diagram, whose outgoing indices start at l while its
sheaves live on the source slice over Y k, on actual derived categories. -/
def harrisEtaleDerivedMixedEvaluation (i : Under l) :
    DerivedCategory (Under l ⥤ Sheaf (X.smallEtaleTopology.over (Y.obj.obj k))
        (ModuleCat.{u} (HarrisCoefficientIntegers L p))) ⥤
      DerivedCategory (Sheaf (X.smallEtaleTopology.over (Y.obj.obj k))
        (ModuleCat.{u} (HarrisCoefficientIntegers L p))) :=
  ((CategoryTheory.evaluation (Under l) (Sheaf (X.smallEtaleTopology.over (Y.obj.obj k))
    (ModuleCat.{u} (HarrisCoefficientIntegers L p)))).obj i).mapDerivedCategory

instance (i : Under l) :
    (harrisEtaleDerivedMixedEvaluation ρ p U m X Y k l i).CommShift ℤ := by
  dsimp [harrisEtaleDerivedMixedEvaluation]
  infer_instance

instance (i : Under l) :
    (harrisEtaleDerivedMixedEvaluation ρ p U m X Y k l i).IsTriangulated := by
  dsimp [harrisEtaleDerivedMixedEvaluation]
  infer_instance

variable [HasDerivedCategory.{wC} (EquivariantDiagram (harrisCongruenceGroups ρ p U m)
  (ModuleCat.{u} (HarrisCoefficientIntegers L p)))]
variable [HasDerivedCategory.{wK}
  (Under k ⥤ Sheaf (X.smallEtaleTopology.over (Y.obj.obj k))
    (ModuleCat.{u} (HarrisCoefficientIntegers L p)))]
variable [HasDerivedCategory.{wL}
  (Under l ⥤ Sheaf (X.smallEtaleTopology.over (Y.obj.obj l))
    (ModuleCat.{u} (HarrisCoefficientIntegers L p)))]

/-- The restricted coefficient endpoint evaluated at a reachable exponent,
compared with the same ordinary sheaf placed in the original cochain degree. -/
def harrisEtaleDerivedRestrictedCoefficientEvaluationIso
    (f : k ⟶ l) (q : ℤ) (i : Under l) :
    (harrisEtaleDerivedMixedEvaluation ρ p U m X Y k l i).obj
        ((etaleSourceRestrictionDerivedFunctor X Y f).obj
          (harrisEtaleDerivedLocalCoefficient ρ p U m X Y hY l q)) ≅
      (DerivedCategory.singleFunctor
        (Sheaf (X.smallEtaleTopology.over (Y.obj.obj k))
          (ModuleCat.{u} (HarrisCoefficientIntegers L p))) q).obj
        (((sourceSliceRestriction X.smallEtaleTopology
          (ModuleCat.{u} (HarrisCoefficientIntegers L p)) Y.obj f).obj
          (harrisEtaleLocalCoefficientSystem ρ p U m X Y hY l)).obj i) :=
  exactDerivedEvaluationSingleIso
    ((CategoryTheory.evaluation (Under l) (Sheaf (X.smallEtaleTopology.over (Y.obj.obj k))
      (ModuleCat.{u} (HarrisCoefficientIntegers L p)))).obj i) q
    (harrisEtaleDerivedRestrictedCoefficientSingleIso ρ p U m X Y hY f q)

def harrisEtaleDerivedRestrictedConstantEvaluationIso
    (f : k ⟶ l) (q : ℤ) (i : Under l) :
    (harrisEtaleDerivedMixedEvaluation ρ p U m X Y k l i).obj
        ((etaleSourceRestrictionDerivedFunctor X Y f).obj
          (harrisEtaleDerivedLocalConstant ρ p U m X Y l q)) ≅
      (DerivedCategory.singleFunctor
        (Sheaf (X.smallEtaleTopology.over (Y.obj.obj k))
          (ModuleCat.{u} (HarrisCoefficientIntegers L p))) q).obj
        (((sourceSliceRestriction X.smallEtaleTopology
          (ModuleCat.{u} (HarrisCoefficientIntegers L p)) Y.obj f).obj
          (harrisEtaleLocalConstantSystem ρ p U m X Y l)).obj i) :=
  exactDerivedEvaluationSingleIso
    ((CategoryTheory.evaluation (Under l) (Sheaf (X.smallEtaleTopology.over (Y.obj.obj k))
      (ModuleCat.{u} (HarrisCoefficientIntegers L p)))).obj i) q
    (harrisEtaleDerivedRestrictedConstantSingleIso ρ p U m X Y f q)

/-- The reindexed coefficient endpoint evaluates at the composite outgoing
arrow f followed by i.hom. -/
def harrisEtaleDerivedReindexedCoefficientEvaluationIso
    (f : k ⟶ l) (q : ℤ) (i : Under l) :
    (harrisEtaleDerivedMixedEvaluation ρ p U m X Y k l i).obj
        ((etaleSourceReindexDerivedFunctor X Y f).obj
          (harrisEtaleDerivedLocalCoefficient ρ p U m X Y hY k q)) ≅
      (DerivedCategory.singleFunctor
        (Sheaf (X.smallEtaleTopology.over (Y.obj.obj k))
          (ModuleCat.{u} (HarrisCoefficientIntegers L p))) q).obj
        ((harrisEtaleLocalCoefficientSystem ρ p U m X Y hY k).obj
          ((Under.map f).obj i)) :=
  exactDerivedEvaluationSingleIso
    ((CategoryTheory.evaluation (Under l) (Sheaf (X.smallEtaleTopology.over (Y.obj.obj k))
      (ModuleCat.{u} (HarrisCoefficientIntegers L p)))).obj i) q
    (harrisEtaleDerivedReindexedCoefficientSingleIso ρ p U m X Y hY f q)

def harrisEtaleDerivedReindexedConstantEvaluationIso
    (f : k ⟶ l) (q : ℤ) (i : Under l) :
    (harrisEtaleDerivedMixedEvaluation ρ p U m X Y k l i).obj
        ((etaleSourceReindexDerivedFunctor X Y f).obj
          (harrisEtaleDerivedLocalConstant ρ p U m X Y k q)) ≅
      (DerivedCategory.singleFunctor
        (Sheaf (X.smallEtaleTopology.over (Y.obj.obj k))
          (ModuleCat.{u} (HarrisCoefficientIntegers L p))) q).obj
        ((harrisEtaleLocalConstantSystem ρ p U m X Y k).obj
          ((Under.map f).obj i)) :=
  exactDerivedEvaluationSingleIso
    ((CategoryTheory.evaluation (Under l) (Sheaf (X.smallEtaleTopology.over (Y.obj.obj k))
      (ModuleCat.{u} (HarrisCoefficientIntegers L p)))).obj i) q
    (harrisEtaleDerivedReindexedConstantSingleIso ρ p U m X Y f q)

/-- Evaluate the constructed associated source change on the actual derived
category of sheaves over the source cover. -/
def harrisEtaleDerivedCoefficientSourceChangeEvaluationIso
    (f : k ⟶ l) (q : ℤ) (i : Under l) :
    (harrisEtaleDerivedMixedEvaluation ρ p U m X Y k l i).obj
        ((etaleSourceRestrictionDerivedFunctor X Y f).obj
          (harrisEtaleDerivedLocalCoefficient ρ p U m X Y hY l q)) ≅
      (harrisEtaleDerivedMixedEvaluation ρ p U m X Y k l i).obj
        ((etaleSourceReindexDerivedFunctor X Y f).obj
          (harrisEtaleDerivedLocalCoefficient ρ p U m X Y hY k q)) :=
  (harrisEtaleDerivedMixedEvaluation ρ p U m X Y k l i).mapIso
    (harrisEtaleDerivedLocalCoefficientSourceChangeIso ρ p U m X Y hY f q)

def harrisEtaleDerivedConstantSourceChangeEvaluationIso
    (f : k ⟶ l) (q : ℤ) (i : Under l) :
    (harrisEtaleDerivedMixedEvaluation ρ p U m X Y k l i).obj
        ((etaleSourceRestrictionDerivedFunctor X Y f).obj
          (harrisEtaleDerivedLocalConstant ρ p U m X Y l q)) ≅
      (harrisEtaleDerivedMixedEvaluation ρ p U m X Y k l i).obj
        ((etaleSourceReindexDerivedFunctor X Y f).obj
          (harrisEtaleDerivedLocalConstant ρ p U m X Y k q)) :=
  (harrisEtaleDerivedMixedEvaluation ρ p U m X Y k l i).mapIso
    (harrisEtaleDerivedLocalConstantSourceChangeIso ρ p U m X Y f q)

/-- Invariant evaluation after actual source restriction, evaluated in the
mixed derived category of sheaves over Y k. -/
def harrisEtaleDerivedRestrictedTrivializationEvaluationIso
    (f : k ⟶ l) (q : ℤ) (i : Under l) :
    (harrisEtaleDerivedMixedEvaluation ρ p U m X Y k l i).obj
        ((etaleSourceRestrictionDerivedFunctor X Y f).obj
          (harrisEtaleDerivedLocalCoefficient ρ p U m X Y hY l q)) ≅
      (harrisEtaleDerivedMixedEvaluation ρ p U m X Y k l i).obj
        ((etaleSourceRestrictionDerivedFunctor X Y f).obj
          (harrisEtaleDerivedLocalConstant ρ p U m X Y l q)) :=
  (harrisEtaleDerivedMixedEvaluation ρ p U m X Y k l i).mapIso
    ((etaleSourceRestrictionDerivedFunctor X Y f).mapIso
      (harrisEtaleDerivedLocalCoefficientIso ρ p U m X Y hY l q))


end Langlands.Shimura.Coefficients
