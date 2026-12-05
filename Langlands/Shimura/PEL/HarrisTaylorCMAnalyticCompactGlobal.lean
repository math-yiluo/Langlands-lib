import Langlands.Geometry.Analytic.SchemeAnalytificationProjectiveCompactness
import Langlands.Geometry.Analytic.GroundFieldExtensionProjectionProper
import Langlands.Geometry.Analytic.GroundFieldChangingQuasiEtaleSite
import Langlands.Sheaf.Equivariant.AnalyticEtaleCompactGlobalComplex
import Langlands.Shimura.PEL.HarrisTaylorCMAnalyticCompactRestriction
import Langlands.Shimura.PEL.HarrisTaylorCMUnramifiedSemilinearGSpaceTower

/-! # Compact and ordinary analytic cohomology complexes at a CM level -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct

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

open Langlands.Analytic.SchemeAnalytification Langlands.Analytic.SaturatedAtlasPresentation
open Langlands.Sheaf.Equivariant.Analytic Opposite

section ProjectiveBaseChange

variable (K : Type) [Field K] [Algebra F K] (U : SmallCMLevel D)

local notation "fieldOver" => cmFieldOverTower D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q K

/-- The projective immersion of the represented level persists over the analytic field. -/
theorem cmFieldOverTower_projective : IsHProjective ((fieldOver).obj U).hom := by
  let chosen := chosenCMLevelRepresentation D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q
  exact (representedCMOverTower_projective D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor chosen U).of_isPullback
      (cmFieldSchemeTower_isPullback D C preservation composition unitCoherence associativity
        comparison symmetry stability square universality dualityNaturality
        polarizationStability compatibility h htor q K U)

end ProjectiveBaseChange

variable (K : Type) [nK : NontriviallyNormedField K] [uK : IsUltrametricDist K]
  [cK : CompleteSpace K] [Algebra F K] (U : SmallCMLevel D)

local notation "fieldOver" => cmFieldOverTower D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q K
local notation "anTower" => cmFieldAnalyticTower D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q K
local notation "original" => cmSchemeTower D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q

/-- The represented analytic level has compact underlying space. -/
theorem cmFieldAnalyticLevel_compactSpace :
    CompactSpace (localizedSpaceFunctor.obj ((anTower).obj U)) := by
  let : LocallyOfFiniteType ((fieldOver).obj U).hom := inferInstance
  exact compactSpace_analytification_of_isHProjective K ((fieldOver).obj U).hom
    (cmFieldOverTower_projective D C preservation composition unitCoherence associativity
      comparison symmetry stability square universality dualityNaturality polarizationStability
      compatibility h htor q K U)

universe w

variable (hSmall : StrongEtaleSmallIndexComparisonStatement.{0})
  (R : Type) [CommRing R] [HasDerivedCategory.{w} (ModuleCat.{1} (ULift.{1, 0} R))]

local notation "space" => Functor.obj anTower U
local notation "analyticCoefficients" => cmFieldAnalyticCoefficientPullback D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q K U hSmall R
set_option quotPrecheck false in
local notation "liftedRing" => ULift.{1, 0} R

/-- Compactly supported and ordinary analytic étale complexes agree for the entire
coefficient inverse system on the represented CM level. -/
def cmFieldAnalyticCompactGlobalComplexIso
    (M : ℕᵒᵖ ⥤ Sheaf ((original).obj U).smallEtaleTopology (ModuleCat.{0} R)) :
    cmFieldAnalyticCompactComplexOf D C preservation composition unitCoherence associativity
        comparison symmetry stability square universality dualityNaturality polarizationStability
        compatibility h htor q K U hSmall R M ≅
      M ⋙ analyticCoefficients ⋙ etaleCoefficientULift space R ⋙
        etaleGlobalComplex.{0, 0, 1, w} space liftedRing := by
  letI := cmFieldAnalyticLevel_compactSpace D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q K U
  let P := chooseCommonPointField.{0, 0, 0} space
  exact Functor.isoWhiskerLeft (M ⋙ analyticCoefficients ⋙ etaleCoefficientULift space R)
    (etaleCompactGlobalComplexIso P.carrier (EtaleSite.geometricPointStatement K P.carrier space)
      liftedRing (cmChosenPointProjection_surjective space))

open Langlands.Analytic (SpaceOverField)
open Langlands.Analytic.AffinoidAtlasPresentation.GroundFieldExtension
  (pointProjection_isProperMap)
open Langlands.Analytic.SpaceOverField
open Langlands.Global.FiniteCompletion

section Unramified

variable (v : Global.FinitePlace F)

local notation "baseTower" => cmUnramifiedBaseAnalyticTower D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q v
local notation "scalarTower" => cmUnramifiedScalarExtendedAnalyticTower D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q v

local notation "Kloc" => Global.FiniteCompletion F v
local notation "Knr" => CompletedUnramified v
local notation "Knorm" => unramifiedBaseNormedField v

private theorem scalarExtendedLevel_compactSpace :
    CompactSpace (localizedSpaceFunctor.obj ((scalarTower).obj U)) := by
  have hX := cmFieldAnalyticLevel_compactSpace D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q Kloc (nK := Knorm)
    (uK := unramifiedBase_ultrametric v) (cK := unramifiedBase_complete v) U
  have hp := @pointProjection_isProperMap Kloc (Knorm).toNormedField
    (unramifiedBase_ultrametric v) (unramifiedBase_complete v) Knr _ _ _
    (completedUnramifiedNormedAlgebra v) ((baseTower).obj U)
  exact ⟨by simpa only [Set.preimage_univ] using hp.isCompact_preimage (@isCompact_univ _ _ hX)⟩

/-- Every level of the semilinear unramified tower has compact Hausdorff underlying space. -/
theorem cmUnramifiedSemilinearGSpaceLevel_isCompactHausdorff
    (hc : CoefficientActionContinuityStatement.{0, 0, 0}) :
    SpaceOverField.IsCompactHausdorff (((cmUnramifiedSemilinearGSpaceTower D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q v hc).obj U).obj.V) := by
  let e := (cmUnramifiedSemilinearPointTowerIso D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q v).app U
  have hc' : CompactSpace ((cmUnramifiedScalarExtendedAnalyticTower D C preservation
      composition unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q v ⋙
        localizedSpaceFunctor).obj U) :=
    scalarExtendedLevel_compactSpace D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q U v
  exact ⟨@Homeomorph.compactSpace _ _ _ _ hc' (TopCat.homeoOfIso e),
    ((cmUnramifiedSemilinearGSpaceTower D C preservation composition unitCoherence associativity
      comparison symmetry stability square universality dualityNaturality polarizationStability
      compatibility h htor q v hc).obj U).property.1⟩

end Unramified

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
