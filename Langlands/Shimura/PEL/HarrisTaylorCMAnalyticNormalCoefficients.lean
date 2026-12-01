import Langlands.Shimura.PEL.HarrisTaylorCMAnalyticCoefficientCohomology
import Langlands.Shimura.PEL.HarrisTaylorCMAnalyticEtaleLevels
import Langlands.Shimura.PEL.HarrisTaylorCMAnalyticNormalAction
import Langlands.Sheaf.Equivariant.AnalyticEtaleInvariantPullback

/-! # Harris coefficients with the residual quotient action on the fine analytic level -/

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
  (kLocal : Type) [NontriviallyNormedField kLocal] [IsUltrametricDist kLocal]
  [CompleteSpace kLocal] [Algebra F kLocal]

open Langlands.Analytic.SchemeAnalytification
open Langlands.Analytic.SaturatedAtlasPresentation

open Langlands.Shimura.Coefficients Opposite
open Langlands.Sheaf.Equivariant.Analytic Langlands.Cohomology

variable (U : SmallCMLevel D) (hSmall : StrongEtaleSmallIndexComparisonStatement.{0})

local notation "anTower" => cmFieldAnalyticTower D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q kLocal

variable [Module.Finite ℚ A]
  {K : Type} [Field K] [NumberField K]
  {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)
  (p : Global.FinitePlace ℚ) (m : ℕ) (hm : m ≠ 0)
  (existence : RelativeDualSchemeExistenceStatement.{0})
  (geometry : RelativeDualSchemeGeometryStatement.{0})
  (hRigid : CMGeometricCoarseRigidity D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    compatibility h htor U.obj)

variable (V : SmallCMLevel D) (hVU : V.obj.subgroup ≤ U.obj.subgroup)
  [(V.obj.subgroup.subgroupOf U.obj.subgroup).Normal]
  (hEt : ∀ {U' V' : SmallCMLevel D} (a : V' ⟶ U'),
    Etale ((cmSchemeTower D C preservation composition unitCoherence associativity comparison
      symmetry stability square universality dualityNaturality polarizationStability compatibility
      h htor q).map a))

local notation "G" => SmallCMResidualGroup D U V
local notation "residualAction" => cmFieldAnalyticNormalQuotientAction D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q kLocal U V hVU
set_option quotPrecheck false in
local notation "levelObject" => (cmFieldAnalyticEtaleLevels D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q kLocal hEt hSmall U).obj
    (Over.mk (smallCMInclusion D hVU))
local notation "ring" => HarrisCoefficientIntegers K p
set_option quotPrecheck false in
local notation "liftedRing" => ULift.{1, 0} ring
local notation "coarseCoefficients" => cmFieldHarrisAnalyticLiftedCoefficientSystem D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q kLocal U hSmall ρ p m hm existence geometry hRigid

local instance : DiscreteTopology (SmallCMResidualGroup D U V) :=
  cmAnalyticNormalResidual_discreteTopology D U V

/-- Pull back the full coefficient system from the coarse analytic level to the
fine level, with equivariance for all twists of the actual residual action. -/
def cmFieldHarrisAnalyticNormalTwistedCoefficients : ℕᵒᵖ ⥤
    Sheaf (twistedEtaleTopology (residualAction).ρAut) (ModuleCat.{1} liftedRing) :=
  coarseCoefficients ⋙ invariantEtaleSheafPullback (residualAction).ρAut (levelObject).prop
    (cmFieldAnalyticNormalProjection_invariant D C preservation composition unitCoherence associativity
      comparison symmetry stability square universality dualityNaturality polarizationStability
      compatibility h htor q kLocal U V hVU) (ModuleCat.{1} liftedRing)

local notation "twistedCoefficients" => cmFieldHarrisAnalyticNormalTwistedCoefficients D C
  preservation composition unitCoherence associativity comparison symmetry stability square
  universality dualityNaturality polarizationStability compatibility h htor q kLocal U hSmall
  ρ p m hm existence geometry hRigid V hVU hEt

/-- When the distinguished lifted tests cover, the same coefficient pullback has
locally discrete sections for the discrete residual quotient. -/
def cmFieldHarrisAnalyticNormalEtaleCoefficients
    (hCovers : (distinguishedLiftSystem (residualAction).ρAut).Covers
      (twistedEtaleTopology (residualAction).ρAut)) : ℕᵒᵖ ⥤
    EtaleGSheaf (residualAction).ρAut (ModuleCat.{1} liftedRing) :=
  coarseCoefficients ⋙ invariantEtaleGSheafPullback (residualAction).ρAut (levelObject).prop
    (cmFieldAnalyticNormalProjection_invariant D C preservation composition unitCoherence associativity
      comparison symmetry stability square universality dualityNaturality polarizationStability
      compatibility h htor q kLocal U V hVU) (ModuleCat.{1} liftedRing) hCovers

universe w

variable [HasDerivedCategory.{w} (SmoothRep.{1, 0, 1} (ULift.{1, 0} (HarrisCoefficientIntegers K p))
  (SmallCMResidualGroup D U V))]

/-- The bounded below compactly supported complexes of the full system on the
fine level, with the residual action. This derives smooth sections on the
whole twisted sheaf category, where the section action of the finite discrete
quotient is automatically smooth. -/
def cmFieldHarrisAnalyticNormalTwistedCompactComplex : ℕᵒᵖ ⥤
    DerivedCategory.Plus (SmoothRep.{1, 0, 1} liftedRing G) :=
  let P := chooseCommonPointField.{0, 0, 0} ((anTower).obj V)
  let : Small.{1} G := small_lift.{0, 1, 0} G
  let := twistedEtale_hasSheafify.{0, 0, 1} ((anTower).obj V) (residualAction).ρAut liftedRing
  let := twistedEtale_enoughInjectives.{0, 0, 1} ((anTower).obj V) (residualAction).ρAut liftedRing
  let := HasDerivedCategory.standard
    (Sheaf (twistedEtaleTopology (residualAction).ρAut) (ModuleCat.{1} liftedRing))
  (twistedCoefficients) ⋙ DerivedPlus.derivedComplex
    (etaleCompactSectionsSmooth P.carrier (residualAction).ρAut
      (EtaleSite.geometricPointStatement kLocal P.carrier ((anTower).obj V)) liftedRing)

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
