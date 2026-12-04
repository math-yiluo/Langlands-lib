import Langlands.Shimura.PEL.HarrisTaylorCMComplexAssociatedSystem
import Langlands.Cohomology.ArtinComparison.InverseImageAssociated

/-! # The classical associated system on the Harris complex level -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace

set_option autoImplicit false
set_option quotPrecheck false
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

set_option hygiene false in
local notation "complexCovers" => cmHarrisComplexCoefficientEtaleDiagram D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q φ U ρ p existence geometry hRigid
set_option hygiene false in
local notation "complexCoverProperty" => cmHarrisComplexCoefficientEtaleDiagram_isFiniteGeometricTorsor
  D C preservation composition unitCoherence associativity comparison symmetry stability
  square universality dualityNaturality polarizationStability compatibility h htor
  q φ U ρ p existence geometry hRigid
local notation "X" => (complexOver).obj U
local notation "Xcl" => ArtinComparison.complexPoints X
local notation "Eopen" => TopCat.LocalHomeomorphOver.opensSheafEquiv Xcl (ModuleCat.{0} R)
local notation "α" => ArtinComparison.inverseImage X R
local notation "S" => TopCat.LocalHomeomorphOver.topology Xcl

private instance : HasSheafify S (ModuleCat.{0} R) :=
  Functor.IsDenseSubsite.hasSheafify_of_isEquivalence (Opens.grothendieckTopology Xcl) S
    (TopCat.LocalHomeomorphOver.opensInclusion Xcl)

/-- The actual Harris coefficient system on the local-homeomorphism site,
written as varying associated sheaves of the topological coefficient covers. -/
def cmHarrisComplexClassicalAssociatedCoefficientSystem : ℕᵒᵖ ⥤ Sheaf S (ModuleCat.{0} R) :=
  ArtinComparison.classicalAssociatedSystem X R complexCovers complexCoverProperty coefficients

set_option hygiene false in
local notation "classicalAssoc" => cmHarrisComplexClassicalAssociatedCoefficientSystem D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q φ U ρ p existence geometry hRigid
set_option hygiene false in
local notation "topSystem" => cmHarrisComplexTopologicalCoefficientSystem D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q φ U ρ p existence geometry hRigid
set_option hygiene false in
local notation "complexSystem" => cmHarrisComplexEtaleCoefficientSystem D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q φ U ρ p existence geometry hRigid

/-- The original analytic coefficient system is the restriction to opens of the
associated system, compatibly with every map in the torsion tower. -/
def cmHarrisComplexTopologicalCoefficientSystemAssociatedIso : topSystem ≅ classicalAssoc ⋙ (Eopen).inverse :=
  Functor.isoWhiskerLeft complexSystem ((Functor.rightUnitor α).symm ≪≫
    Functor.isoWhiskerLeft α (Eopen).unitIso ≪≫ (Functor.associator _ _ _).symm) ≪≫
  (Functor.associator _ _ _).symm ≪≫
  Functor.isoWhiskerRight
    (Functor.isoWhiskerRight
      (cmHarrisComplexEtaleCoefficientSystemAssociatedIso D C preservation composition
        unitCoherence associativity comparison symmetry stability square universality
        dualityNaturality polarizationStability compatibility h htor q φ U ρ p existence geometry hRigid)
      (α ⋙ (Eopen).functor) ≪≫
    ArtinComparison.inverseImageAssociatedSystemIso X R complexCovers complexCoverProperty coefficients)
    (Eopen).inverse

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
