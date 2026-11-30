import Langlands.Shimura.PEL.HarrisTaylorCMAnalyticNormalAction
import Langlands.Sheaf.Equivariant.AnalyticCompactProbeGSpaceCohomology

/-! # Compactly supported complexes of analytic normal CM levels -/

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
  (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [Algebra F K]

open Langlands.Analytic.SchemeAnalytification
open Langlands.Analytic.SaturatedAtlasPresentation

open Opposite Langlands.Cohomology Langlands.Sheaf.Equivariant.Analytic

universe w

variable (U V : SmallCMLevel D) (hVU : V.obj.subgroup ≤ U.obj.subgroup)
  [(V.obj.subgroup.subgroupOf U.obj.subgroup).Normal]
  (R : Type 1) [CommRing R]

local notation "G" => SmallCMResidualGroup D U V
local notation "space" => cmFieldAnalyticNormalGSpace D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q K U V hVU

local instance : DiscreteTopology (SmallCMResidualGroup D U V) :=
  cmAnalyticNormalResidual_discreteTopology D U V

/-- The module sheaves with the compact-probe local discreteness condition for the
actual residual action on the analytification of the fine level. -/
abbrev CMAnalyticNormalModuleSheaf :=
  CompactProbeQuasiEtaleGSheaf (space).obj.ρAut (ModuleCat.{1} R)

local notation "Coefficients" => CMAnalyticNormalModuleSheaf D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q K U V hVU R

/-- Smooth compactly supported cohomology of the given module sheaf on the actual
fine level, carrying the action of the original residual quotient. -/
def cmFieldAnalyticNormalCompactCohomology (d : ℕ) :
    Coefficients ⥤ SmoothRep.{1, 0, 1} R G :=
  compactProbeGSpaceCompactCohomology.{0, 0, 0} space R d

variable [HasDerivedCategory.{w} (SmoothRep.{1, 0, 1} R (SmallCMResidualGroup D U V))]

/-- The bounded below derived compactly supported complex for the actual analytic
residual action. -/
def cmFieldAnalyticNormalCompactComplex :
    Coefficients ⥤ DerivedCategory.Plus (SmoothRep.{1, 0, 1} R G) :=
  compactProbeGSpaceCompactComplex.{0, 0, 0} space R

/-- Cohomology of the derived complex recovers the degreewise functor with its
residual quotient action. -/
def cmFieldAnalyticNormalCompactHomologyIso (F : Coefficients) (d : ℕ) :
    (DerivedCategory.Plus.homologyFunctor (SmoothRep.{1, 0, 1} R G) d).obj
        ((cmFieldAnalyticNormalCompactComplex D C preservation composition unitCoherence
          associativity comparison symmetry stability square universality dualityNaturality
          polarizationStability compatibility h htor q K U V hVU R).obj F) ≅
      (cmFieldAnalyticNormalCompactCohomology D C preservation composition unitCoherence
        associativity comparison symmetry stability square universality dualityNaturality
        polarizationStability compatibility h htor q K U V hVU R d).obj F :=
  compactProbeGSpaceCompactHomologyIso.{0, 0, 0} space R F d

/-- A diagram of coefficient systems on the actual normal level gives the diagram of
compactly supported complexes with its original coefficient transition maps. -/
def cmFieldAnalyticNormalCompactCoefficientSystem (T : ℕᵒᵖ ⥤ Coefficients) :
    ℕᵒᵖ ⥤ DerivedCategory.Plus (SmoothRep.{1, 0, 1} R G) :=
  compactProbeGSpaceCompactCoefficientSystem.{0, 0, 0} space R T

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
