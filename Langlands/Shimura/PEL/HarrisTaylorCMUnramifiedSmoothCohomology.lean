import Langlands.Shimura.PEL.HarrisTaylorCMUnramifiedSemilinearGSpaceTower
import Langlands.Shimura.PEL.HarrisTaylorCMAnalyticCoefficientCohomology
import Langlands.Cohomology.CoefficientSemilinearSmoothCohomology
import Langlands.Geometry.Analytic.FixedFieldHausdorffEtaleRestriction

/-! # Smooth unramified Galois cohomology of the local analytic CM levels -/

noncomputable section

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField _root_.Algebra Langlands.AbelianScheme HarrisPolarizedWeilLevel
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open Langlands.AlgebraicGeometry.FiniteEtale Langlands.GroupScheme

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [IsQuadraticExtension ℚ L] [Algebra L F]
  {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution n
    (harrisCMSection E (algebraMap L F) τ₀))
  (preservation : pullbackTensorComparisonIsIsoStatement.{0})
  (composition : PullbackTensorCompositionStatement.{0})
  (unitCoherence : PullbackTensorUnitCoherenceStatement.{0})
  (associativity : ExplicitPullbackTensorAssociativityStatement.{0})
  (comparison : TensorMonoidalLeftUnitorComparisonStatement.{0})
  (symmetry : PullbackTensorSymmetryStatement.{0})
  (stability : PicardZeroPullbackStatement.{0})
  (square : MumfordBundlePicardZeroStatement.{0})
  (universality : PicardZeroUniversalBaseChangeStatement.{0})
  (dualityNaturality : DualAbelianBaseChangeNaturalityStatement.{0})
  (polarizationStability : PolarizationBaseChangeStatement.{0})
  (compatibility : RelativeFiniteWeilTransitionStatement.{0})
  (h : Global.RationalProfiniteIntegerAdeleComparison)
  (htor : TorsionFiniteEtaleStatement.{0})

open Langlands.AlgebraicGeometry

variable (q : CMRepresentabilityStatement D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor)

open Langlands.Analytic (CompleteUltrametricField SpaceOverField)
open Langlands.Analytic.SpaceOverField
open Langlands.Analytic.SaturatedAtlasPresentation (GroundFieldExtensionEtaleStatement etale
  etaleTopology StrongEtaleSmallIndexComparisonStatement)
open Langlands.Global.FiniteCompletion
open Langlands.Sheaf.Equivariant
open Langlands.Shimura.Coefficients

variable (v : Global.FinitePlace F)

local notation "K₀" => unramifiedBaseAnalyticField v
local notation "fieldInclusion" => unramifiedAnalyticFieldInclusion v
local notation "galois" => UnramifiedGaloisGroup v

local notation "baseTower" => cmUnramifiedBaseAnalyticTower D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q v

/-- A level of the local CM tower in the compatible localization, as a Hausdorff
analytic space over the finite-place completion indexing étale test sites. -/
def cmUnramifiedFixedFieldBase (U : SmallCMLevel D) :
    (fixedFieldHausdorffProperty.{0, 0} K₀).FullSubcategory :=
  ⟨(cmUnramifiedCompatibleBaseAnalyticTower D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q v).obj U,
    cmUnramifiedCompatibleBaseAnalyticTower_t2Space D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q v U⟩

local notation "base" => cmUnramifiedFixedFieldBase D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q v

universe w w'

/-- Restrict an étale sheaf on a level of the local analytic CM tower to the
Hausdorff étale test objects over the corresponding compatible analytic space. -/
def cmUnramifiedHausdorffEtaleRestriction (U : SmallCMLevel D) (B : Type w) [Category.{w'} B] :
    Sheaf (@etaleTopology (Global.FiniteCompletion F v) (unramifiedBaseNormedField v).toNormedField
      (unramifiedBase_ultrametric v) (unramifiedBase_complete v) ((baseTower).obj U)) B ⥤
      Sheaf (fixedFieldHausdorffTopology etale ((base) U)) B :=
  saturationInverseEtaleRestriction (K := K₀) ((baseTower).obj U)
    (cmUnramifiedCompatibleBaseAnalyticTower_t2Space D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q v U) B

variable (hc : CoefficientActionContinuityStatement.{0, 0, 0})
  (hE : GroundFieldExtensionEtaleStatement.{0, 0, 0})
  (U : SmallCMLevel D)
  [refinements : (semilinearCompactLiftSystem
    ((cmUnramifiedSemilinearGSpaceTower D C preservation composition unitCoherence associativity
      comparison symmetry stability square universality dualityNaturality polarizationStability
      compatibility h htor q v hc).obj U).obj.ρAut).HasFiniteEquivariantRefinements
    (varyingFieldTwistedQuasiEtaleTopology
      ((cmUnramifiedSemilinearGSpaceTower D C preservation composition unitCoherence associativity
        comparison symmetry stability square universality dualityNaturality polarizationStability
        compatibility h htor q v hc).obj U).obj.ρAut)]
include refinements

/-- The `d`-th smooth cohomology of an étale sheaf on a level of the local
analytic CM tower, after scalar extension to the completed maximal unramified
extension: restrict to Hausdorff étale test objects, take the smooth sheaf of
the scalar extension with the coefficient action of the unramified Galois
group, and take right derived smooth global sections. The coefficient ring `R`
is used through its copy `ULift R` in universe one. -/
def cmUnramifiedSmoothCohomology (R : Type) [CommRing R] (d : ℕ) :
    Sheaf (@etaleTopology (Global.FiniteCompletion F v) (unramifiedBaseNormedField v).toNormedField
      (unramifiedBase_ultrametric v) (unramifiedBase_complete v) ((baseTower).obj U))
        (ModuleCat.{1} (ULift.{1, 0} R)) ⥤
      SmoothRep.{1, 0, 1} (ULift.{1, 0} R) galois :=
  cmUnramifiedHausdorffEtaleRestriction D C preservation composition unitCoherence associativity
      comparison symmetry stability square universality dualityNaturality polarizationStability
      compatibility h htor q v U (ModuleCat.{1} (ULift.{1, 0} R)) ⋙
    coefficientSmoothCohomology.{0, 0, 0, 0} fieldInclusion hc galois
      (unramifiedIsometricGaloisAction v) (unramifiedIsometricGaloisAction_orbitContinuous v) hE
      ((base) U) (ULift.{1, 0} R) (refinements := refinements) d

variable (hSmall : StrongEtaleSmallIndexComparisonStatement.{0}) [Module.Finite ℚ A]
  {K : Type} [Field K] [NumberField K]
  {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)
  (p : Global.FinitePlace ℚ) (m : ℕ) (hm : m ≠ 0)
  (existence : RelativeDualSchemeExistenceStatement.{0})
  (geometry : RelativeDualSchemeGeometryStatement.{0})
  (hRigid : CMGeometricCoarseRigidity D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    compatibility h htor U.obj)

/-- The `d`-th smooth unramified Galois cohomology of the full Harris coefficient
system on a level of the local analytic CM tower, with all its reduction maps:
the actual analytic coefficient sheaves over the finite-place completion, with
scalars in the universe-one copy of the coefficient integers, followed by
`cmUnramifiedSmoothCohomology`. -/
def cmUnramifiedHarrisSmoothCohomology (d : ℕ) :
    ℕᵒᵖ ⥤ SmoothRep.{1, 0, 1} (ULift.{1, 0} (HarrisCoefficientIntegers K p)) galois :=
  letI := unramifiedBaseNormedField v
  letI := unramifiedBase_ultrametric v
  letI := unramifiedBase_complete v
  cmFieldHarrisAnalyticLiftedCoefficientSystem D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q (Global.FiniteCompletion F v) U hSmall ρ p m hm
      existence geometry hRigid ⋙
    cmUnramifiedSmoothCohomology D C preservation composition unitCoherence associativity
      comparison symmetry stability square universality dualityNaturality polarizationStability
      compatibility h htor q v hc hE U (refinements := refinements)
      (HarrisCoefficientIntegers K p) d

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
