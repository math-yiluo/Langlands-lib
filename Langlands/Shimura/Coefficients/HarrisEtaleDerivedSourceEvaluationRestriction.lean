import Langlands.Shimura.Coefficients.HarrisEtaleDerivedSourceEvaluationMaps

/-! # Single-degree recovery after Harris source restriction -/

noncomputable section

universe u wC wK wL wM wT

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Shimura.Coefficients

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Langlands.Global
open Langlands.Sheaf Langlands.Cohomology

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

variable [HasDerivedCategory.{wC} (EquivariantDiagram (harrisCongruenceGroups ρ p U m)
  (ModuleCat.{u} (HarrisCoefficientIntegers L p)))]
variable [HasDerivedCategory.{wK}
  (Under k ⥤ Sheaf (X.smallEtaleTopology.over (Y.obj.obj k))
    (ModuleCat.{u} (HarrisCoefficientIntegers L p)))]
variable [HasDerivedCategory.{wL}
  (Under l ⥤ Sheaf (X.smallEtaleTopology.over (Y.obj.obj l))
    (ModuleCat.{u} (HarrisCoefficientIntegers L p)))]

omit [HasDerivedCategory.{wK}
  (Under k ⥤ Sheaf (X.smallEtaleTopology.over (Y.obj.obj k))
    (ModuleCat.{u} (HarrisCoefficientIntegers L p)))] in
set_option maxHeartbeats 400000 in
/-- Evaluated restriction recovers pullback of the original invariant
section evaluation along the outgoing arrow from l. -/
@[reassoc] theorem harrisEtaleDerivedRestrictedTrivializationEvaluationIso_single
    (f : k ⟶ l) (q : ℤ) (i : Under l) :
    (harrisEtaleDerivedRestrictedCoefficientEvaluationIso ρ p U m X Y hY k l f q i).inv ≫
        (harrisEtaleDerivedRestrictedTrivializationEvaluationIso ρ p U m X Y hY k l f q i).hom ≫
        (harrisEtaleDerivedRestrictedConstantEvaluationIso ρ p U m X Y k l f q i).hom =
      (DerivedCategory.singleFunctor
        (Sheaf (X.smallEtaleTopology.over (Y.obj.obj k))
          (ModuleCat.{u} (HarrisCoefficientIntegers L p))) q).map
        ((X.smallEtaleTopology.overMapPullback
          (ModuleCat.{u} (HarrisCoefficientIntegers L p)) (Y.obj.map f)).map
            (etaleAssociatedEvaluationAlong X Y (harrisCoefficientDiagram ρ p U m)
              i.right (Y.obj.map i.hom))) :=
  exactDerivedEvaluation_twice_single
    (sourceSliceRestriction X.smallEtaleTopology
      (ModuleCat.{u} (HarrisCoefficientIntegers L p)) Y.obj f)
    ((CategoryTheory.evaluation (Under l) (Sheaf (X.smallEtaleTopology.over (Y.obj.obj k))
      (ModuleCat.{u} (HarrisCoefficientIntegers L p)))).obj i) q
    (harrisEtaleDerivedLocalCoefficientSingleIso ρ p U m X Y hY l q)
    (harrisEtaleDerivedLocalConstantSingleIso ρ p U m X Y l q)
    (harrisEtaleDerivedLocalCoefficientIso ρ p U m X Y hY l q).hom
    (harrisEtaleLocalCoefficientDiagramIso ρ p U m X Y hY l).hom
    (harrisEtaleDerivedLocalCoefficientIso_single ρ p U m X Y hY l q)
    (congrArg ((X.smallEtaleTopology.overMapPullback
      (ModuleCat.{u} (HarrisCoefficientIntegers L p)) (Y.obj.map f)).map)
      (harrisEtaleLocalCoefficientDiagramIso_hom_app ρ p U m X Y hY l i))

end Langlands.Shimura.Coefficients
