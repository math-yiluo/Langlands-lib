import Langlands.Shimura.Coefficients.HarrisEtaleDerivedSourceEvaluationMaps

/-! # Evaluating Harris associated source change in a single degree -/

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

set_option maxHeartbeats 400000 in
/-- Through the constructed endpoint comparisons, evaluated coefficient
source change recovers the original ordinary component in degree q. -/
@[reassoc] theorem harrisEtaleDerivedCoefficientSourceChangeEvaluationIso_single
    (f : k ⟶ l) (q : ℤ) (i : Under l) :
    (harrisEtaleDerivedRestrictedCoefficientEvaluationIso ρ p U m X Y hY k l f q i).inv ≫
        (harrisEtaleDerivedCoefficientSourceChangeEvaluationIso ρ p U m X Y hY k l f q i).hom ≫
        (harrisEtaleDerivedReindexedCoefficientEvaluationIso ρ p U m X Y hY k l f q i).hom =
      (DerivedCategory.singleFunctor
        (Sheaf (X.smallEtaleTopology.over (Y.obj.obj k))
          (ModuleCat.{u} (HarrisCoefficientIntegers L p))) q).map
        ((harrisEtaleLocalCoefficientSourceChangeIso ρ p U m X Y hY f).hom.app i) :=
  exactDerivedSquareIso_evaluation_single (etaleAssociatedSourceSystemFunctor X Y hY l)
    (etaleAssociatedSourceSystemFunctor X Y hY k)
    (sourceSliceRestriction X.smallEtaleTopology
      (ModuleCat.{u} (HarrisCoefficientIntegers L p)) Y.obj f)
    (sourceSliceReindex X.smallEtaleTopology
      (ModuleCat.{u} (HarrisCoefficientIntegers L p)) Y.obj f)
    (etaleAssociatedSourceChangeFunctorIso X Y hY f)
    ((CategoryTheory.evaluation (Under l) (Sheaf (X.smallEtaleTopology.over (Y.obj.obj k))
      (ModuleCat.{u} (HarrisCoefficientIntegers L p)))).obj i)
    (harrisCoefficientDiagram ρ p U m) q


end Langlands.Shimura.Coefficients
