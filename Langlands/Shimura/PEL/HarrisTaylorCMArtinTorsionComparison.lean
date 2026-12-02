import Langlands.Shimura.PEL.HarrisTaylorCMComplexEtaleBaseChange
import Langlands.Cohomology.ArtinComparison.Statement
import Langlands.Cohomology.EtaleFiniteness.LocallyConstantInverseImage

/-! # Artin comparison on the torsion coefficient diagrams of the Harris CM tower -/

noncomputable section

universe wS wT wR

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

set_option autoImplicit false
set_option quotPrecheck false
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

/-- The levels after complex base change are smooth. -/
instance cmHarrisComplexLevel_smooth : Smooth ((complexOver).obj U).hom :=
  inferInstanceAs (Smooth (pullback.snd ((geometricOver).obj U).hom
    (Spec.map (CommRingCat.ofHom φ))))

/-- The levels after complex base change are proper. -/
instance cmHarrisComplexLevel_isProper : IsProper ((complexOver).obj U).hom :=
  inferInstanceAs (IsProper (pullback.snd ((geometricOver).obj U).hom
    (Spec.map (CommRingCat.ofHom φ))))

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
local notation "system" => cmHarrisGeometricCoefficientSystem D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q U ρ p m hm
  existence geometry hRigid

/-- The coefficient diagram on the small étale site of the complex level. -/
def cmHarrisComplexEtaleCoefficientSystem :
    ℕᵒᵖ ⥤ EtaleDerivedSections.ModuleSheaf Xcomplex R :=
  system ⋙ EtaleInverseImage.inverseImage pr R

set_option hygiene false in
local notation "complexSystem" => cmHarrisComplexEtaleCoefficientSystem D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q φ U ρ p existence geometry hRigid

set_option hygiene false in
local notation "classicalLevel" => ArtinComparison.complexPoints ((complexOver).obj U)

set_option hygiene false in
local notation "analyticInverseImage" => ArtinComparison.inverseImage ((complexOver).obj U) R

/-- The torsion coefficient diagram on the opens of the complex point space. -/
def cmHarrisComplexTopologicalCoefficientSystem :
    ℕᵒᵖ ⥤ TopologicalDerivedSections.ModuleSheaf classicalLevel R :=
  complexSystem ⋙ analyticInverseImage

set_option hygiene false in
local notation "topSystem" => cmHarrisComplexTopologicalCoefficientSystem D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q φ U ρ p existence geometry hRigid

/-- Each complex étale coefficient stage is finite locally constant. -/
theorem cmHarrisComplexEtaleCoefficientSystem_isFiniteLocallyConstant (r : ℕᵒᵖ) :
    IsFiniteLocallyConstantEtaleSheaf ((complexSystem).obj r) :=
  (HarrisCMCohomology.cmHarrisGeometricCoefficientSystem_isFiniteLocallyConstant D C
    preservation composition unitCoherence associativity comparison symmetry stability square
    universality dualityNaturality polarizationStability compatibility h htor q U ρ p m hm
    existence geometry hRigid r).inverseImage pr

variable [HasDerivedCategory.{wS} (EtaleDerivedSections.ModuleSheaf Xbar R)]
  [HasDerivedCategory.{wT} (EtaleDerivedSections.ModuleSheaf Xcomplex R)]
  [HasDerivedCategory.{wR} (ModuleCat.{0} R)]

set_option maxHeartbeats 800000 in
/-- Artin comparison after the étale base-change isomorphism, natural in the torsion stage. -/
def cmHarrisGeometricToTopologicalTorsionCohomologyIso
    (artin : ArtinComparison.ArtinCohomologyComparisonStatement) (i : ℕ) :
    system ⋙ EtaleDerivedSections.cohomology Xbar R i ≅
      topSystem ⋙ TopologicalDerivedSections.ordinaryCohomology classicalLevel R i := by
  let includeCoefficients := ArtinComparison.finiteLocallyConstantInclusion Xcomplex R
  let liftedSystem := ObjectProperty.lift _ complexSystem
    (cmHarrisComplexEtaleCoefficientSystem_isFiniteLocallyConstant D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q φ U ρ p existence geometry hRigid)
  let e := (artin ((complexOver).obj U) R i).some
  exact cmHarrisComplexTorsionCohomologyIso D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q φ U ρ p existence geometry hRigid i ≪≫
      Functor.associator liftedSystem includeCoefficients _ ≪≫
      Functor.isoWhiskerLeft liftedSystem e ≪≫
      (Functor.associator liftedSystem includeCoefficients _).symm ≪≫
      (Functor.associator complexSystem analyticInverseImage _).symm

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
