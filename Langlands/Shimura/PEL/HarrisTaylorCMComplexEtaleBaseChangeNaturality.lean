import Langlands.Geometry.EtaleCoefficientDiagramCohomologyPullback
import Langlands.Shimura.PEL.HarrisTaylorCMComplexCoefficientCoverLevels
import Langlands.Shimura.PEL.HarrisTaylorCMScaledGaloisCohomology

/-! # Naturality of complex étale base change on the scaled Harris CM tower -/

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
set_option hygiene false in
local notation "atIdentity" => CategoryTheory.Prod.sectL (J) (SingleObj.star Galois)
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

set_option hygiene false in
local notation "complexProjection(" U ")" => cmHarrisComplexProjectionToGeometric
  D C preservation composition unitCoherence associativity comparison symmetry stability
  square universality dualityNaturality polarizationStability compatibility h htor q φ U

set_option hygiene false in
local notation "galoisSchemes" => cmScaledGeometricGaloisSchemes D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q p ρ

/-- The complex CM levels indexed by scaled levels and torsion stages. -/
def cmHarrisScaledComplexSchemes : J ⥤ Scheme.{0}ᵒᵖ :=
  CategoryTheory.Prod.fst _ _ ⋙
    (cmScaledLevelForget D p ρ ⋙ complexOver ⋙ Over.forget _).op

set_option hygiene false in
local notation "complexSchemes" => cmHarrisScaledComplexSchemes D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q φ p ρ

/-- Complex base-change projections commute with the scheme maps of the scaled transporters. -/
def cmHarrisScaledComplexProjection : atIdentity ⋙ galoisSchemes ⟶ complexSchemes where
  app x := (complexProjection(level(x))).op
  naturality {x y} a := by
    apply Quiver.Hom.unop_inj
    let b := CMScaledLevel.Hom.hom a.1.unop
    change complexProjection(level(y)) ≫
        (cmGeometricGaloisMap D C preservation composition unitCoherence associativity
          comparison symmetry stability square universality dualityNaturality
          polarizationStability compatibility h htor q (1 : Galois)).app level(y) ≫
          ((geometricOver).map b).left =
      ((complexOver).map b).left ≫ complexProjection(level(x))
    rw [cmGeometricGaloisMap_app_one]
    erw [Category.id_comp]
    exact (cmHarrisComplexProjection_map D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q φ b).symm

set_option hygiene false in
local notation "scaledProjection" => cmHarrisScaledComplexProjection D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q φ p ρ

variable (existence : RelativeDualSchemeExistenceStatement.{0})
  (geometry : RelativeDualSchemeGeometryStatement.{0})
  (hRigid : ∀ U : SmallCMLevel D, CMGeometricCoarseRigidity D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    compatibility h htor U.obj)

set_option hygiene false in
local notation "galoisCoefficients" => cmHarrisScaledGeometricGaloisCoefficientDiagram D C
  preservation composition unitCoherence associativity comparison symmetry stability square
  universality dualityNaturality polarizationStability compatibility h htor q p ρ existence
  geometry hRigid

/-- The inverse image of the geometric coefficients, with the original scaled coefficient
transitions transported across the commuting complex base-change squares. -/
def cmHarrisScaledComplexCoefficientDiagram : CoefficientDiagram R complexSchemes :=
  CoefficientDiagram.pullback R scaledProjection ((galoisCoefficients).reindex atIdentity)

set_option hygiene false in
local notation "complexCoefficients" => cmHarrisScaledComplexCoefficientDiagram D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q φ p ρ existence geometry hRigid

variable [∀ U : SmallCMLevel D, HasDerivedCategory.{wS}
    (EtaleDerivedSections.ModuleSheaf ((geometricSchemes).obj U) R)]
  [∀ U : SmallCMLevel D, HasDerivedCategory.{wT}
    (EtaleDerivedSections.ModuleSheaf ((complexOver).obj U).left R)]
  [HasDerivedCategory.{wR} (ModuleCat.{0} R)]

private instance geometricSectionHasDerivedCategory (x : J) :
    HasDerivedCategory.{wS}
      (EtaleDerivedSections.ModuleSheaf (((atIdentity) ⋙ galoisSchemes).obj x).unop R) :=
  inferInstanceAs (HasDerivedCategory.{wS}
    (EtaleDerivedSections.ModuleSheaf ((geometricSchemes).obj level(x)) R))

instance cmHarrisScaledComplexSchemes_hasDerivedCategory (x : J) :
    HasDerivedCategory.{wT} (EtaleDerivedSections.ModuleSheaf ((complexSchemes).obj x).unop R) :=
  inferInstanceAs (HasDerivedCategory.{wT}
    (EtaleDerivedSections.ModuleSheaf ((complexOver).obj level(x)).left R))

set_option hygiene false in
local notation "scaledCohomologyActions" => cmHarrisScaledGaloisCohomologyAction D C
  preservation composition unitCoherence associativity comparison symmetry stability square
  universality dualityNaturality polarizationStability compatibility h htor q p ρ existence
  geometry hRigid

/-- Complex étale base change identifies the torsion cohomology over the full scaled level
and stage category. Its components are the proper smooth base-change pullbacks. -/
def cmHarrisScaledComplexTorsionCohomologyIso (i : ℕ) :
    scaledCohomologyActions i ⋙ Action.forget (ModuleCat.{0} R) Galois ≅
      (complexCoefficients).cohomology i := by
  let η := CoefficientDiagram.cohomologyPullbackNatTrans.{0, _, _, wS, wT, wR} scaledProjection
    ((galoisCoefficients).reindex atIdentity) i
  haveI (x : J) : IsIso (η.app x) := by
    let _ : HasDerivedCategory.{wS}
        (EtaleDerivedSections.ModuleSheaf ((geometricOver).obj level(x)).left R) :=
      inferInstanceAs (HasDerivedCategory.{wS}
        (EtaleDerivedSections.ModuleSheaf ((geometricSchemes).obj level(x)) R))
    change IsIso
      ((cmHarrisComplexTorsionCohomologyIso.{wS, wT, wR} D C preservation composition unitCoherence
        associativity comparison symmetry stability square universality dualityNaturality
        polarizationStability compatibility h htor q φ level(x) ρ p existence geometry
        (hRigid level(x)) i).hom.app x.2)
    infer_instance
  haveI : IsIso η := NatIso.isIso_of_isIso_app η
  exact asIso η

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
