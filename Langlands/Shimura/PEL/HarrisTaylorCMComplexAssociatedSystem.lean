import Langlands.Shimura.PEL.HarrisTaylorCMArtinTorsionComparison
import Langlands.Shimura.PEL.HarrisTaylorCMGeometricInverseImageComparison

/-! # The finite-torsor description of the complex étale coefficient system -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField _root_.Algebra Langlands.AbelianScheme HarrisPolarizedWeilLevel
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open Langlands.Shimura.Coefficients Langlands.Cohomology Langlands.Geometry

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

set_option hygiene false in
local notation "geometricOver" => cmGeometricOverTower D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q

variable (φ : AlgebraicClosure F →+* ℂ)

set_option hygiene false in
local notation "complexOver" => cmHarrisComplexOverTower D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q φ

variable (U : SmallCMLevel D)

set_option hygiene false in
local notation "Xbar" => ((geometricOver).obj U).left
set_option hygiene false in
local notation "Xcomplex" => ((complexOver).obj U).left

set_option hygiene false in
local notation "pr" => cmHarrisComplexProjectionToGeometric D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q φ U

variable [Module.Finite ℚ A]
  {K : Type} [Field K] [NumberField K]
  {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)
  (p : Global.FinitePlace ℚ)
  (existence : RelativeDualSchemeExistenceStatement.{0})
  (geometry : RelativeDualSchemeGeometryStatement.{0})
  (hRigid : CMGeometricCoarseRigidity D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    compatibility h htor U.obj)

set_option hygiene false in
local notation "R" => HarrisCoefficientIntegers K p
set_option hygiene false in
local notation "m" => harrisCoefficientPrime p
set_option hygiene false in
local notation "hm" => harrisCoefficientPrime_ne_zero p
set_option hygiene false in
local notation "groups" => cmHarrisCoefficientGroups D ρ p U m hm
set_option hygiene false in
local notation "coefficients" => cmHarrisCoefficientDiagram D ρ p U m hm
set_option hygiene false in
local notation "geometricCovers" => cmHarrisGeometricCoefficientEtaleDiagram D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q U ρ p m hm
  existence geometry hRigid
set_option hygiene false in
local notation "geometricCoverProperty" => cmHarrisGeometricCoefficientEtaleDiagram_isFiniteGeometricTorsor
  D C preservation composition unitCoherence associativity comparison symmetry stability
  square universality dualityNaturality polarizationStability compatibility h htor
  q U ρ p m hm existence geometry hRigid

/-- The Harris coefficient covers after base change to the complex level. -/
def cmHarrisComplexCoefficientEtaleDiagram : EquivariantDiagram groups (Xcomplex).Etale :=
  (etaleTorsorDiagramPullback pr groups).obj geometricCovers

set_option hygiene false in
local notation "complexCovers" => cmHarrisComplexCoefficientEtaleDiagram D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q φ U ρ p existence geometry hRigid

/-- The complex coefficient covers are finite geometric torsors. -/
theorem cmHarrisComplexCoefficientEtaleDiagram_isFiniteGeometricTorsor (r : ℕᵒᵖ) :
    IsFiniteGeometricTorsor Xcomplex ((complexCovers).action r) :=
  etaleTorsorDiagramPullback_isFiniteGeometricTorsor pr groups geometricCovers
    geometricCoverProperty r

set_option hygiene false in
local notation "complexCoverProperty" => cmHarrisComplexCoefficientEtaleDiagram_isFiniteGeometricTorsor
  D C preservation composition unitCoherence associativity comparison symmetry stability
  square universality dualityNaturality polarizationStability compatibility h htor
  q φ U ρ p existence geometry hRigid

/-- The diagram associated to the complex finite torsors and the original coefficient actions. -/
def cmHarrisComplexAssociatedCoefficientSystem :
    ℕᵒᵖ ⥤ EtaleDerivedSections.ModuleSheaf Xcomplex R :=
  etaleAssociatedVaryingSystem Xcomplex complexCovers complexCoverProperty coefficients

/-- The complex étale coefficient system is the system associated to the base-changed
Harris torsors. This comparison is natural in all torsion reductions. -/
def cmHarrisComplexEtaleCoefficientSystemAssociatedIso :
    cmHarrisComplexEtaleCoefficientSystem D C preservation composition unitCoherence
        associativity comparison symmetry stability square universality dualityNaturality
        polarizationStability compatibility h htor q φ U ρ p existence geometry hRigid ≅
      cmHarrisComplexAssociatedCoefficientSystem D C preservation composition unitCoherence
        associativity comparison symmetry stability square universality dualityNaturality
        polarizationStability compatibility h htor q φ U ρ p existence geometry hRigid :=
  Functor.isoWhiskerRight
      (cmHarrisGeometricCoefficientSystemAssociatedIso D C preservation composition unitCoherence
        associativity comparison symmetry stability square universality dualityNaturality
        polarizationStability compatibility h htor q U ρ p m hm existence geometry hRigid)
      (EtaleInverseImage.inverseImage pr R) ≪≫
    (etaleAssociatedVaryingSystemInverseImage pr R geometricCovers geometricCoverProperty).app
      coefficients

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
