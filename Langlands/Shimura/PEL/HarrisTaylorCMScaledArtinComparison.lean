import Langlands.Cohomology.ArtinComparison.CanonicalAcyclic
import Langlands.Cohomology.ArtinComparison.EtaleCoefficientDiagram
import Langlands.Shimura.PEL.HarrisTaylorCMArtinTorsionComparison
import Langlands.Shimura.PEL.HarrisTaylorCMComplexEtaleBaseChangeNaturality
import Langlands.Shimura.PEL.HarrisTaylorCMGeometricTransporterEtale

/-! # The canonical Artin comparison on the scaled Harris CM tower -/

noncomputable section

universe wS wT wR

open CategoryTheory AlgebraicGeometry Opposite

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField _root_.Algebra Langlands.AbelianScheme HarrisPolarizedWeilLevel
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules Langlands.AlgebraicGeometry
open Langlands.Shimura.Coefficients Langlands.Cohomology Langlands.Geometry
open EtaleGeometricDiagram
open ArtinComparison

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
  (q : CMRepresentabilityStatement D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor)
  (φ : AlgebraicClosure F →+* ℂ)
  [Module.Finite ℚ A]
  {K : Type} [Field K] [NumberField K]
  {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
  (p : Global.FinitePlace ℚ)
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)

set_option hygiene false in
local notation "R" => HarrisCoefficientIntegers K p
set_option hygiene false in
local notation "Galois" => Field.absoluteGaloisGroup F
set_option hygiene false in
local notation "J" => (CMScaledLevel D ρ p)ᵒᵖ × ℕᵒᵖ
local notation "level(" x ")" => (x).1.unop.level

set_option hygiene false in
local notation "geometricOver" => cmGeometricOverTower D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q

set_option hygiene false in
local notation "geometricSchemes" => cmGeometricSchemeTower D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q

set_option hygiene false in
local notation "complexOver" => cmHarrisComplexOverTower D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q φ

/-- The complex levels as complex schemes, indexed by scaled levels and torsion stages. -/
def cmHarrisScaledComplexOverDiagram : J ⥤ (Over (Spec (.of ℂ)))ᵒᵖ :=
  CategoryTheory.Prod.fst _ _ ⋙ (cmScaledLevelForget D p ρ ⋙ complexOver).op

set_option hygiene false in
local notation "complexDiagram" => cmHarrisScaledComplexOverDiagram D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q φ p ρ

variable (existence : RelativeDualSchemeExistenceStatement.{0})
  (geometry : RelativeDualSchemeGeometryStatement.{0})
  (hRigid : ∀ U : SmallCMLevel D, CMGeometricCoarseRigidity D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    compatibility h htor U.obj)

include existence geometry hRigid in
/-- The arrows of the scaled complex scheme diagram are étale. -/
theorem cmHarrisScaledComplexOverDiagram_etale {x y : J} (a : x ⟶ y) :
    Etale ((complexDiagram).map a).unop.left := by
  let b := CMScaledLevel.Hom.hom a.1.unop
  change Etale ((complexOver).map b).left
  have hg : Etale ((geometricOver).map b).left :=
    cmGeometricSchemeTower_map_etale_of_dominantCriterion D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q existence geometry hRigid
      DominantUnramifiedEtaleProof.dominantUnramifiedEtale b
  exact MorphismProperty.of_isPullback (P := @Etale)
    (cmHarrisComplexLevelMap_isPullback D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q φ b) hg

set_option hygiene false in
local notation "complexCoefficients" => cmHarrisScaledComplexCoefficientDiagram D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q φ p ρ existence geometry hRigid

private instance complexDiagramLocallyOfFiniteType (x : J) :
    LocallyOfFiniteType (((complexDiagram).obj x).unop).hom :=
  inferInstanceAs (LocallyOfFiniteType ((complexOver).obj level(x)).hom)

private theorem complexCoefficients_finiteLocallyConstant (x : J) :
    IsFiniteLocallyConstantEtaleSheaf ((complexCoefficients).obj x) := by
  change IsFiniteLocallyConstantEtaleSheaf
    ((cmHarrisComplexEtaleCoefficientSystem D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q φ level(x) ρ p existence geometry
      (hRigid level(x))).obj x.2)
  exact cmHarrisComplexEtaleCoefficientSystem_isFiniteLocallyConstant D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q φ level(x) ρ p existence geometry (hRigid level(x)) x.2

variable (hunit : ∀ U : SmallCMLevel D, UnitIsIso ((complexOver).obj U) R)
  (hacyclic : ∀ U : SmallCMLevel D, HasAcyclicInverseImage ((complexOver).obj U) R)

set_option hygiene false in
local notation "complexDiagramEtale" => cmHarrisScaledComplexOverDiagram_etale D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q φ p ρ existence geometry hRigid

include hunit hacyclic in
private theorem complexDiagramArtin_isIso (i : ℕ) (x : J) :
    IsIso ((cohomologyComparison (((complexDiagram).obj x).unop) R i).app
      ((complexCoefficients).obj x)) := by
  have hF := complexCoefficients_finiteLocallyConstant D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    dualityNaturality polarizationStability compatibility h htor q φ p ρ existence geometry hRigid x
  exact isIso_cohomologyComparison_of_unit_and_acyclic ((complexOver).obj level(x)) R
    ((complexCoefficients).obj x) (hunit level(x) _ hF) (hacyclic level(x) _ hF) i

set_option hygiene false in
local notation "vertexArtinIsIso" => complexDiagramArtin_isIso D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q φ p ρ existence geometry hRigid
  hunit hacyclic

variable [∀ U : SmallCMLevel D, HasDerivedCategory.{wS}
    (EtaleDerivedSections.ModuleSheaf ((geometricSchemes).obj U) R)]
  [∀ U : SmallCMLevel D, HasDerivedCategory.{wT}
    (EtaleDerivedSections.ModuleSheaf ((complexOver).obj U).left R)]
  [HasDerivedCategory.{wR} (ModuleCat.{0} R)]

private instance complexDiagramHasDerivedCategory (x : J) :
    HasDerivedCategory.{wT} (EtaleDerivedSections.ModuleSheaf
      ((((complexDiagram) ⋙ (Over.forget (Spec (.of ℂ))).op).obj x).unop) R) :=
  inferInstanceAs (HasDerivedCategory.{wT}
    (EtaleDerivedSections.ModuleSheaf ((complexOver).obj level(x)).left R))

/-- Ordinary torsion cohomology on the complex point spaces, with the
transporter and torsion reduction maps of the scaled coefficient diagram. -/
def cmHarrisScaledTopologicalTorsionCohomology (i : ℕ) : J ⥤ ModuleCat.{0} R :=
  classicalCoefficientCohomology complexDiagram complexCoefficients
    complexDiagramEtale i (vertexArtinIsIso i)

set_option hygiene false in
local notation "scaledCohomologyActions" => cmHarrisScaledGaloisCohomologyAction D C
  preservation composition unitCoherence associativity comparison symmetry stability square
  universality dualityNaturality polarizationStability compatibility h htor q p ρ existence
  geometry hRigid

set_option maxHeartbeats 1500000 in
/-- The canonical Artin comparison after complex base change on the full
scaled level and torsion stage category, under the Artin vanishing inputs. -/
def cmHarrisScaledTopologicalTorsionCohomologyIso (i : ℕ) :
    scaledCohomologyActions i ⋙ Action.forget (ModuleCat.{0} R) Galois ≅
      cmHarrisScaledTopologicalTorsionCohomology D C preservation composition
        unitCoherence associativity comparison symmetry stability square universality
        dualityNaturality polarizationStability compatibility h htor q φ p ρ existence geometry
        hRigid hunit hacyclic i := by
  letI (x : J) : HasDerivedCategory.{wT}
      (EtaleDerivedSections.ModuleSheaf
        ((((complexDiagram) ⋙ (Over.forget (Spec (.of ℂ))).op).obj x).unop) R) :=
    inferInstanceAs (HasDerivedCategory.{wT}
      (EtaleDerivedSections.ModuleSheaf ((complexOver).obj level(x)).left R))
  exact cmHarrisScaledComplexTorsionCohomologyIso.{wS, wT, wR} D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    dualityNaturality polarizationStability compatibility h htor q φ p ρ existence geometry
    hRigid i ≪≫
      canonicalCoefficientCohomologyIso complexDiagram complexCoefficients
        complexDiagramEtale i (vertexArtinIsIso i)

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
