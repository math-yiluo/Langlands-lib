import Langlands.Shimura.PEL.HarrisTaylorCMAnalyticCompactRestriction
import Langlands.Shimura.PEL.HarrisTaylorCMLevelTransport
import Langlands.Geometry.EtaleCoefficientSystemTransport
import Langlands.Geometry.Analytic.StrongEtaleSmallIndexComparisonProof

/-! # Compactly supported analytic complexes with scaled Harris transport -/

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1600000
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
  (kLocal : Type) [NontriviallyNormedField kLocal] [IsUltrametricDist kLocal]
  [CompleteSpace kLocal] [Algebra F kLocal]

open Langlands.Analytic.SaturatedAtlasPresentation
open Langlands.Shimura.Coefficients Langlands.Geometry

variable (existence : RelativeDualSchemeExistenceStatement.{0})
  (geometry : RelativeDualSchemeGeometryStatement.{0})
  (hRigid : ∀ U : SmallCMLevel D, CMGeometricCoarseRigidity D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    compatibility h htor U.obj)
  [Module.Finite ℚ A]
  {K : Type} [Field K] [NumberField K] (p : Global.FinitePlace ℚ)
  {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)

local notation "original" => cmSchemeTower D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q
set_option quotPrecheck false in
local notation "levelSchemes" => (cmScaledLevelForget D p ρ ⋙ original).op
local notation "coefficientRing" => HarrisCoefficientIntegers K p
local notation "coefficients" => cmHarrisScaledCoefficientDiagram D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q existence geometry hRigid p ρ
set_option quotPrecheck false in
local notation "smallIndex" => strongEtaleSmallIndexComparison.{0}

include existence geometry hRigid in
private theorem scaledLevelEtale {X Y : (CMScaledLevel D ρ p)ᵒᵖ} (a : X ⟶ Y) :
    Etale ((levelSchemes).map a).unop :=
  cmSchemeTower_map_etale_of_dominantCriterion D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor existence geometry hRigid
    DominantUnramifiedEtaleProof.dominantUnramifiedEtale q (CMScaledLevel.Hom.hom a.unop)

local notation "levelEtale" => scaledLevelEtale D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q existence geometry hRigid p ρ

include existence geometry hRigid in
private theorem scaledLevelFinite {X Y : (CMScaledLevel D ρ p)ᵒᵖ} (a : X ⟶ Y) :
    IsFinite ((levelSchemes).map a).unop :=
  cmSchemeTower_map_isFinite_of_dominantCriterion D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor existence geometry hRigid
    DominantUnramifiedEtaleProof.dominantUnramifiedEtale q (CMScaledLevel.Hom.hom a.unop)

local notation "levelFinite" => scaledLevelFinite D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q existence geometry hRigid p ρ

local notation "stageSystem" X:max => EtalePullback.CoefficientDiagram.fiber
  (S := levelSchemes) (hS := levelEtale) (coefficients) (op X)
local notation "coefficientMap" a:max => EtalePullback.CoefficientDiagram.fiberMap
  (S := levelSchemes) (hS := levelEtale) (coefficients) a

universe w

variable [HasDerivedCategory.{w} (ModuleCat.{1} (ULift.{1, 0} (HarrisCoefficientIntegers K p)))]

/-- At each scaled CM level, the bounded-below compactly supported complexes of the
whole Harris inverse diagram on the represented analytic level. -/
def cmHarrisScaledAnalyticCompactComplex (X : CMScaledLevel D ρ p) :
    ℕᵒᵖ ⥤ DerivedCategory.Plus (ModuleCat.{1} (ULift.{1, 0} coefficientRing)) :=
  cmFieldAnalyticCompactComplexOf D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q kLocal X.level smallIndex coefficientRing
    (stageSystem X)

local notation "complexAt" => cmHarrisScaledAnalyticCompactComplex D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q kLocal existence geometry hRigid p ρ

local notation "compactRestriction" => cmFieldAnalyticCompactComplexRestriction D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q kLocal

private def scaledCompactMap {X Y : (CMScaledLevel D ρ p)ᵒᵖ} (a : X ⟶ Y) :
    complexAt X.unop ⟶ complexAt Y.unop :=
  compactRestriction (CMScaledLevel.Hom.hom a.unop) smallIndex coefficientRing
    ((levelEtale) a) ((levelFinite) a) (stageSystem X.unop) (stageSystem Y.unop) (coefficientMap a)

local notation "compactMap" => scaledCompactMap D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q kLocal existence geometry hRigid p ρ

/-- Proper restriction along the actual finite étale transporter, using the Harris
coefficient map at every stage of the inverse system. -/
def cmHarrisScaledAnalyticCompactComplexMap {X Y : CMScaledLevel D ρ p} (a : X ⟶ Y) :
    complexAt Y ⟶ complexAt X :=
  compactMap a.op

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 2400 in
/-- The actual scaled level tower acts contravariantly on the inverse diagrams of
bounded-below analytic compactly supported complexes. -/
def cmHarrisScaledAnalyticCompactComplexTower :
    (CMScaledLevel D ρ p)ᵒᵖ ⥤ ℕᵒᵖ ⥤
      DerivedCategory.Plus (ModuleCat.{1} (ULift.{1, 0} coefficientRing)) where
  obj X := complexAt X.unop
  map a := compactMap a
  map_id X := by
    change compactRestriction (𝟙 X.unop.level) smallIndex coefficientRing
      ((levelEtale) (𝟙 X)) ((levelFinite) (𝟙 X))
      (stageSystem X.unop) (stageSystem X.unop) (coefficientMap (𝟙 X)) = 𝟙 _
    rw [EtalePullback.CoefficientDiagram.fiberMap_id (S := levelSchemes) (hS := levelEtale)
      (coefficients) X]
    exact cmFieldAnalyticCompactComplexRestriction_id D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q kLocal smallIndex coefficientRing
      ((levelEtale) (𝟙 X)) ((levelFinite) (𝟙 X)) (stageSystem X.unop)
  map_comp {X Y Z} a b :=
    (cmFieldAnalyticCompactComplexRestriction_comp D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q kLocal
      (CMScaledLevel.Hom.hom a.unop) smallIndex coefficientRing (CMScaledLevel.Hom.hom b.unop)
      ((levelEtale) a) ((levelEtale) b) ((levelEtale) (a ≫ b))
      ((levelFinite) a) ((levelFinite) b) ((levelFinite) (a ≫ b))
      (stageSystem X.unop) (stageSystem Y.unop) (stageSystem Z.unop)
      (coefficientMap a) (coefficientMap b) (coefficientMap (a ≫ b))
      (EtalePullback.CoefficientDiagram.fiberMap_comp (S := levelSchemes) (hS := levelEtale)
        (coefficients) a b)).symm

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
