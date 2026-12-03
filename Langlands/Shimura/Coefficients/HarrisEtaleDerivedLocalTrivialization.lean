import Langlands.Shimura.Coefficients.HarrisEtaleLocalTrivialization
import Langlands.Shimura.Coefficients.VaryingCoverDerivedLocalTrivialization

/-! # Harris coefficient trivialization on actual derived categories -/

noncomputable section

universe u wC wS wT

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Shimura.Coefficients

open CategoryTheory AlgebraicGeometry Langlands.Global

private theorem isoConjugation
    {B : Type*} [Category* B] {x₁ x₂ y₁ y₂ : B}
    (α : x₁ ≅ x₂) (β : y₁ ≅ y₂) {f : x₁ ⟶ y₁} {g : x₂ ⟶ y₂}
    (h : f = α.hom ≫ g ≫ β.inv) :
    α.inv ≫ f ≫ β.hom = g := by
  rw [h]
  simp [Category.assoc]

private theorem mapIso_conjugation
    {C D B T : Type*} [Category* C] [Category* D] [Category* B] [Category* T]
    (J : C ⥤ B) (K : D ⥤ T) (E : B ⥤ T) (F : C ⥤ D)
    (e : J ⋙ E ≅ F ⋙ K) {x y : C} {a b : B}
    (α : a ≅ J.obj x) (β : b ≅ J.obj y) (f : a ⟶ b) (g : x ⟶ y)
    (h : α.inv ≫ f ≫ β.hom = J.map g) :
    (E.mapIso α ≪≫ e.app x).inv ≫ E.map f ≫ (E.mapIso β ≪≫ e.app y).hom =
      K.map (F.map g) := by
  calc
    _ = e.inv.app x ≫ E.map (α.inv ≫ f ≫ β.hom) ≫ e.hom.app y := by
      simp only [Iso.trans_inv, Iso.trans_hom, Functor.mapIso_inv, Functor.mapIso_hom,
        Iso.app_inv, Iso.app_hom, Functor.map_comp, Category.assoc]
    _ = _ := by
      rw [h]
      simpa only [Functor.comp_map, Category.assoc, Iso.inv_hom_id_app_assoc] using
        congrArg (fun f => e.inv.app x ≫ f) (e.hom.naturality g)

private theorem derivedSingle_conjugation
    {C S : Type*} [Category* C] [Category* S] [Abelian C] [Abelian S]
    [HasDerivedCategory.{wC} C] [HasDerivedCategory.{wS} S]
    (F G : C ⥤ S) [F.Additive] [G.Additive]
    [Limits.PreservesFiniteLimits F] [Limits.PreservesFiniteColimits F]
    [Limits.PreservesFiniteLimits G] [Limits.PreservesFiniteColimits G]
    (τ : F ⟶ G) (e : F.mapDerivedCategory ≅ G.mapDerivedCategory)
    (he : e.hom = τ.mapDerivedCategory) (M : C) (q : ℤ) :
    ((F.mapDerivedCategorySingleFunctor q).app M).inv ≫
        (e.app ((DerivedCategory.singleFunctor C q).obj M)).hom ≫
        ((G.mapDerivedCategorySingleFunctor q).app M).hom =
      (DerivedCategory.singleFunctor S q).map (τ.app M) := by
  apply isoConjugation ((F.mapDerivedCategorySingleFunctor q).app M)
    ((G.mapDerivedCategorySingleFunctor q).app M)
  rw [Iso.app_hom, he]
  exact NatTrans.mapDerivedCategory_app_singleFunctor_obj τ M q

variable {A : Type u} [Ring A] [Algebra ℚ A] [Module.Finite ℚ A]
variable {L : Type u} [Field L] [NumberField L]
variable {W : Type u} [AddCommGroup W] [Module L W] [Module.Finite L W]
variable {σ : AlgebraInvolution ℚ A} (ρ : (σ.baseChange L).AlgebraicRepresentation W)
variable (p : FinitePlace ℚ) (U : CompactOpenLevel σ.FiniteAdelicPoints) (m : ℕ)
variable (X : Scheme.{u})
variable (Y : EquivariantDiagram (harrisCongruenceGroups ρ p U m) X.Etale)
variable (hY : ∀ n, IsFiniteGeometricTorsor X (Y.action n)) (k : ℕᵒᵖ)

attribute [local instance] etaleAssociatedSourceSystemFunctorPreservesFiniteLimits
  etaleAssociatedSourceSystemFunctorPreservesFiniteColimits

variable [HasDerivedCategory.{wC} (EquivariantDiagram (harrisCongruenceGroups ρ p U m) (ModuleCat.{u}
    (HarrisCoefficientIntegers L p)))] [HasDerivedCategory.{wS} (Under k ⥤ (Sheaf
    (X.smallEtaleTopology.over (Y.obj.obj k)) (ModuleCat.{u} (HarrisCoefficientIntegers L p))))]

/-- Derive the source-local coefficient construction on the whole Harris
lattice diagram placed in degree q. -/
def harrisEtaleDerivedLocalCoefficient (q : ℤ) : DerivedCategory (Under k ⥤ (Sheaf
    (X.smallEtaleTopology.over (Y.obj.obj k)) (ModuleCat.{u} (HarrisCoefficientIntegers L p)))) :=
  (etaleAssociatedSourceDerivedFunctor X Y hY k).obj
    ((DerivedCategory.singleFunctor (EquivariantDiagram (harrisCongruenceGroups ρ p U m)
        (ModuleCat.{u} (HarrisCoefficientIntegers L p))) q).obj (harrisCoefficientDiagram ρ p U m))

/-- The same construction for the original coefficient reductions made
constant on the source torsor. -/
def harrisEtaleDerivedLocalConstant (q : ℤ) : DerivedCategory (Under k ⥤ (Sheaf
    (X.smallEtaleTopology.over (Y.obj.obj k)) (ModuleCat.{u} (HarrisCoefficientIntegers L p)))) :=
  (etaleConstantSourceDerivedFunctor X Y k).obj
    ((DerivedCategory.singleFunctor (EquivariantDiagram (harrisCongruenceGroups ρ p U m)
        (ModuleCat.{u} (HarrisCoefficientIntegers L p))) q).obj (harrisCoefficientDiagram ρ p U m))

/-- Actual derived invariant evaluation for the full Harris coefficient
diagram through k. -/
def harrisEtaleDerivedLocalCoefficientIso (q : ℤ) :
    harrisEtaleDerivedLocalCoefficient ρ p U m X Y hY k q ≅
      harrisEtaleDerivedLocalConstant ρ p U m X Y k q :=
  (etaleAssociatedSourceDerivedTrivialization X Y hY k).app
    ((DerivedCategory.singleFunctor (EquivariantDiagram (harrisCongruenceGroups ρ p U m)
        (ModuleCat.{u} (HarrisCoefficientIntegers L p))) q).obj (harrisCoefficientDiagram ρ p U m))

/-- Canonical comparison with the ordinary local coefficient diagram placed
in the same single degree. -/
def harrisEtaleDerivedLocalCoefficientSingleIso (q : ℤ) :
    harrisEtaleDerivedLocalCoefficient ρ p U m X Y hY k q ≅
      (DerivedCategory.singleFunctor (Under k ⥤ (Sheaf (X.smallEtaleTopology.over (Y.obj.obj k))
          (ModuleCat.{u} (HarrisCoefficientIntegers L p)))) q).obj
        (harrisEtaleLocalCoefficientSystem ρ p U m X Y hY k) :=
  ((etaleAssociatedSourceSystemFunctor X Y hY k).mapDerivedCategorySingleFunctor q).app
      (harrisCoefficientDiagram ρ p U m)

/-- The constant-source derived object likewise recovers the ordinary
full-lattice constant diagram. -/
def harrisEtaleDerivedLocalConstantSingleIso (q : ℤ) :
    harrisEtaleDerivedLocalConstant ρ p U m X Y k q ≅
      (DerivedCategory.singleFunctor (Under k ⥤ (Sheaf (X.smallEtaleTopology.over (Y.obj.obj k))
          (ModuleCat.{u} (HarrisCoefficientIntegers L p)))) q).obj
        (harrisEtaleLocalConstantSystem ρ p U m X Y k) :=
  ((etaleConstantSourceSystemFunctor X Y k).mapDerivedCategorySingleFunctor q).app
      (harrisCoefficientDiagram ρ p U m)

/-- Conjugating by the canonical single-degree comparisons gives exactly
the existing ordinary Harris diagram trivialization. -/
@[reassoc]
theorem harrisEtaleDerivedLocalCoefficientIso_single (q : ℤ) :
    (harrisEtaleDerivedLocalCoefficientSingleIso ρ p U m X Y hY k q).inv ≫
        (harrisEtaleDerivedLocalCoefficientIso ρ p U m X Y hY k q).hom ≫
        (harrisEtaleDerivedLocalConstantSingleIso ρ p U m X Y k q).hom =
      (DerivedCategory.singleFunctor (Under k ⥤ (Sheaf (X.smallEtaleTopology.over (Y.obj.obj k))
          (ModuleCat.{u} (HarrisCoefficientIntegers L p)))) q).map
        (harrisEtaleLocalCoefficientDiagramIso ρ p U m X Y hY k).hom :=
  derivedSingle_conjugation (etaleAssociatedSourceSystemFunctor X Y hY k)
    (etaleConstantSourceSystemFunctor X Y k)
    (etaleAssociatedSourceTrivializationFunctor X Y hY k).hom
    (etaleAssociatedSourceDerivedTrivialization X Y hY k)
    (etaleAssociatedSourceDerivedTrivialization_hom X Y hY k)
    (harrisCoefficientDiagram ρ p U m) q

variable [HasDerivedCategory.{wT} (Sheaf (X.smallEtaleTopology.over (Y.obj.obj k)) (ModuleCat.{u}
    (HarrisCoefficientIntegers L p)))]

/-- Evaluation of a reachable coefficient level on actual derived categories. -/
def harrisEtaleDerivedLocalEvaluation (i : Under k) :
    DerivedCategory (Under k ⥤ (Sheaf (X.smallEtaleTopology.over (Y.obj.obj k)) (ModuleCat.{u}
        (HarrisCoefficientIntegers L p)))) ⥤ DerivedCategory (Sheaf (X.smallEtaleTopology.over
        (Y.obj.obj k)) (ModuleCat.{u} (HarrisCoefficientIntegers L p))) :=
  ((CategoryTheory.evaluation (Under k) (Sheaf (X.smallEtaleTopology.over (Y.obj.obj k))
      (ModuleCat.{u} (HarrisCoefficientIntegers L p)))).obj i).mapDerivedCategory

instance (i : Under k) :
    (harrisEtaleDerivedLocalEvaluation ρ p U m X Y k i).CommShift ℤ := by
  dsimp [harrisEtaleDerivedLocalEvaluation]
  infer_instance

instance (i : Under k) :
    (harrisEtaleDerivedLocalEvaluation ρ p U m X Y k i).IsTriangulated := by
  dsimp [harrisEtaleDerivedLocalEvaluation]
  infer_instance

/-- Evaluating the coefficient single-degree comparison and then commuting
evaluation with singleFunctor. -/
def harrisEtaleDerivedLocalCoefficientEvaluationIso (q : ℤ) (i : Under k) :
    (harrisEtaleDerivedLocalEvaluation ρ p U m X Y k i).obj
        (harrisEtaleDerivedLocalCoefficient ρ p U m X Y hY k q) ≅
      (DerivedCategory.singleFunctor (Sheaf (X.smallEtaleTopology.over (Y.obj.obj k)) (ModuleCat.{u}
          (HarrisCoefficientIntegers L p))) q).obj
        ((harrisEtaleLocalCoefficientSystem ρ p U m X Y hY k).obj i) :=
  (harrisEtaleDerivedLocalEvaluation ρ p U m X Y k i).mapIso
      (harrisEtaleDerivedLocalCoefficientSingleIso ρ p U m X Y hY k q) ≪≫
    (((CategoryTheory.evaluation (Under k) (Sheaf (X.smallEtaleTopology.over (Y.obj.obj k))
        (ModuleCat.{u} (HarrisCoefficientIntegers L p)))).obj i).mapDerivedCategorySingleFunctor
        q).app
      (harrisEtaleLocalCoefficientSystem ρ p U m X Y hY k)

/-- The corresponding evaluated comparison for the original coefficient
reductions made constant on the source torsor. -/
def harrisEtaleDerivedLocalConstantEvaluationIso (q : ℤ) (i : Under k) :
    (harrisEtaleDerivedLocalEvaluation ρ p U m X Y k i).obj
        (harrisEtaleDerivedLocalConstant ρ p U m X Y k q) ≅
      (DerivedCategory.singleFunctor (Sheaf (X.smallEtaleTopology.over (Y.obj.obj k)) (ModuleCat.{u}
          (HarrisCoefficientIntegers L p))) q).obj
        ((harrisEtaleLocalConstantSystem ρ p U m X Y k).obj i) :=
  (harrisEtaleDerivedLocalEvaluation ρ p U m X Y k i).mapIso
      (harrisEtaleDerivedLocalConstantSingleIso ρ p U m X Y k q) ≪≫
    (((CategoryTheory.evaluation (Under k) (Sheaf (X.smallEtaleTopology.over (Y.obj.obj k))
        (ModuleCat.{u} (HarrisCoefficientIntegers L p)))).obj i).mapDerivedCategorySingleFunctor
        q).app
      (harrisEtaleLocalConstantSystem ρ p U m X Y k)

/-- Every derived level component recovers the original invariant-section
evaluation along the genuine map of torsor covers. -/
@[reassoc]
theorem harrisEtaleDerivedLocalCoefficientIso_evaluation (q : ℤ) (i : Under k) :
    (harrisEtaleDerivedLocalCoefficientEvaluationIso ρ p U m X Y hY k q i).inv ≫
        (harrisEtaleDerivedLocalEvaluation ρ p U m X Y k i).map
          (harrisEtaleDerivedLocalCoefficientIso ρ p U m X Y hY k q).hom ≫
        (harrisEtaleDerivedLocalConstantEvaluationIso ρ p U m X Y k q i).hom =
      (DerivedCategory.singleFunctor (Sheaf (X.smallEtaleTopology.over (Y.obj.obj k)) (ModuleCat.{u}
          (HarrisCoefficientIntegers L p))) q).map
        (etaleAssociatedEvaluationAlong X Y (harrisCoefficientDiagram ρ p U m) i.right (Y.obj.map
            i.hom)) := by
  let E := (CategoryTheory.evaluation (Under k) (Sheaf (X.smallEtaleTopology.over (Y.obj.obj k))
      (ModuleCat.{u} (HarrisCoefficientIntegers L p)))).obj i
  simp only [harrisEtaleDerivedLocalCoefficientEvaluationIso,
    harrisEtaleDerivedLocalConstantEvaluationIso]
  exact mapIso_conjugation (DerivedCategory.singleFunctor _ q)
    (DerivedCategory.singleFunctor _ q) E.mapDerivedCategory E
    (E.mapDerivedCategorySingleFunctor q)
    (harrisEtaleDerivedLocalCoefficientSingleIso ρ p U m X Y hY k q)
    (harrisEtaleDerivedLocalConstantSingleIso ρ p U m X Y k q)
    (harrisEtaleDerivedLocalCoefficientIso ρ p U m X Y hY k q).hom
    (harrisEtaleLocalCoefficientDiagramIso ρ p U m X Y hY k).hom
    (harrisEtaleDerivedLocalCoefficientIso_single ρ p U m X Y hY k q)

/-- At the identity level the recovered derived map is exactly the original
single-exponent Harris coefficient trivialization placed in degree q. -/
@[reassoc]
theorem harrisEtaleDerivedLocalCoefficientIso_identity (q : ℤ) :
    (harrisEtaleDerivedLocalCoefficientEvaluationIso ρ p U m X Y hY k q
        (Under.mk (𝟙 k))).inv ≫
      (harrisEtaleDerivedLocalEvaluation ρ p U m X Y k (Under.mk (𝟙 k))).map
        (harrisEtaleDerivedLocalCoefficientIso ρ p U m X Y hY k q).hom ≫
      (harrisEtaleDerivedLocalConstantEvaluationIso ρ p U m X Y k q
        (Under.mk (𝟙 k))).hom =
    (DerivedCategory.singleFunctor (Sheaf (X.smallEtaleTopology.over (Y.obj.obj k)) (ModuleCat.{u}
        (HarrisCoefficientIntegers L p))) q).map
      (harrisEtaleCoefficientTrivialization ρ p U m X Y hY k).hom :=
  (harrisEtaleDerivedLocalCoefficientIso_evaluation ρ p U m X Y hY k q (Under.mk (𝟙 k))).trans
    (congrArg (DerivedCategory.singleFunctor _ q).map
      (harrisEtaleLocalCoefficientDiagramIso_identity_hom ρ p U m X Y hY k))

end Langlands.Shimura.Coefficients
