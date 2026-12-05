import Langlands.Shimura.PEL.HarrisComplexPointPeriods
import Langlands.Shimura.PEL.HarrisComplexChart
import Langlands.Shimura.PEL.HarrisComplexPeriodVariation
import Langlands.AbelianScheme.ComplexPeriodNeighborhoodTate
import Langlands.AbelianScheme.ComplexPeriodNeighborhoodSign
import Langlands.Shimura.PEL.HarrisRegularPeriodLevelContinuity

/-! # Continuity of the period comparison on complex points -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField _root_.Algebra Langlands.AbelianScheme Global
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules Langlands.SchemeModule
open Langlands.GroupScheme HarrisRegularPeriod HarrisPolarizedWeilLevel
open Langlands.AlgebraicGeometry.FiniteEtale Langlands.AlgebraicGeometry.PointTopology
open GroupScheme.Tate (Index)
open Langlands.AlgebraicGeometry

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
  [Module.Finite ℚ A]
  (preservation : pullbackTensorComparisonIsIsoStatement.{0})
  (composition : PullbackTensorCompositionStatement.{0})
  (unitCoherence : PullbackTensorUnitCoherenceStatement.{0})
  (associativity : ExplicitPullbackTensorAssociativityStatement.{0})
  (comparison : TensorMonoidalLeftUnitorComparisonStatement.{0})
  (symmetry : PullbackTensorSymmetryStatement.{0})
  (stability : PicardZeroPullbackStatement.{0})
  (square : MumfordBundlePicardZeroStatement.{0})
  (universality : PicardZeroUniversalBaseChangeStatement.{0})
  (compatibility : RelativeFiniteWeilTransitionStatement.{0})
  (h : RationalProfiniteIntegerAdeleComparison)
  (u : ComplexExponentialSystem)
  (hpol : ComplexPolarizationRiemannStatement)
  (hreal : HarrisRealHodgeComparisonStatement D C)
  (hR : ComplexRiemannStatement)
  (harith : HarrisFormArithmeticStatement D)

local notation "hΦ" => isCMSection_harrisCMSection E (algebraMap L F) τ₀
set_option quotPrecheck false in
local notation "β" => Spec.map (CommRingCat.ofHom
  ((cmHarrisComplexEmbedding D C).comp (algebraMap F (AlgebraicClosure F))))
local notation "I" => HarrisRegularFormClasses D

variable (dualityNaturality : DualAbelianBaseChangeNaturalityStatement.{0})
  (polarizationStability : PolarizationBaseChangeStatement.{0})
  (htor : TorsionFiniteEtaleStatement.{0})
  (q : CMRepresentabilityStatement D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor)

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

local notation "DisBases" => ComponentwiseAdmissibleCMBaseCategory D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
local notation "chosen" => chosenCMLevelRepresentation D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q
local notation "overTower" => representedCMOverTower D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor chosen
local notation "complexTest" => cmHarrisComplexTest D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  (cmHarrisComplexEmbedding D C)
local notation "points" => cmHarrisSchemeComplexPoints D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q (cmHarrisComplexEmbedding D C)
local notation "overHomeomorph" => cmHarrisComplexPointsOverHomeomorph D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q (cmHarrisComplexEmbedding D C)
local notation "pointedEquiv" => cmHarrisComplexPointedClassEquiv D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q (cmHarrisComplexEmbedding D C)
local notation "component" => componentCMBase D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality
local notation "connected" => cmConnectedFieldTest D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality β
local notation "chartPt" => chartPoint D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality (cmHarrisComplexEmbedding D C)
local notation "chartArrow" => chartComponentArrow D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality (cmHarrisComplexEmbedding D C)
local notation "chartCls" => chartClass D C preservation composition unitCoherence associativity
  comparison symmetry stability square universality dualityNaturality polarizationStability
  compatibility h htor q

local notation "XC" => complexLevelScheme D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q (cmHarrisComplexEmbedding D C)
local notation "SC" => chartFamilyBase D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q (cmHarrisComplexEmbedding D C)
local notation "chartIncl" => chartFamilyInclusion D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q (cmHarrisComplexEmbedding D C)
local notation "chartArr" => chartFamilyArrow D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q (cmHarrisComplexEmbedding D C)
local notation "chartT" => complexChartBase D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q (cmHarrisComplexEmbedding D C)
local notation "chartG" => complexChartMap D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q (cmHarrisComplexEmbedding D C)
local notation "levelHomeo" => complexLevelPointHomeomorph D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q (cmHarrisComplexEmbedding D C)

/-- The complex point of the geometric level attached to a complex point of
the component of a chart. -/
def chartComplexPoint (V : SmallCMLevel D) (U : (XC V).left.Opens) [IsLocallyNoetherian U]
    (c : _root_.ConnectedComponents U) (r : RationalPoint ℂ (SC V U c)) : points V :=
  letI := cmHarrisSchemeComplexTopology D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q (cmHarrisComplexEmbedding D C) V
  letI := rationalSchemeTopology ℂ (XC V)
  (levelHomeo V).symm (r ≫ chartIncl V U c)

omit [Module.Finite ℚ A] in
/-- On a connected chart every complex point lands in the given component. -/
theorem chartComponent_eq (V : SmallCMLevel D) (U : (XC V).left.Opens) [IsLocallyNoetherian U]
    [ConnectedSpace U] (c : _root_.ConnectedComponents U) (r : RationalPoint ℂ (SC V U c)) :
    componentMap (chartArr V U c r).hom.left fieldTestComponent = c := by
  have : PreconnectedSpace (chartT V U).obj.left := inferInstanceAs (PreconnectedSpace U)
  exact Subsingleton.elim _ _

omit [Module.Finite ℚ A] in
/-- The chart points are equal to the points of the component, as morphisms
from the field test. -/
theorem chartPoint_eq (V : SmallCMLevel D) (U : (XC V).left.Opens) [IsLocallyNoetherian U]
    [ConnectedSpace U] (c : _root_.ConnectedComponents U) (r : RationalPoint ℂ (SC V U c)) :
    chartPt (chartT V U) (chartArr V U c r) c
        (chartComponent_eq D C preservation composition unitCoherence associativity comparison
          symmetry stability square universality compatibility h dualityNaturality
          polarizationStability htor q V U c r) = r.left :=
  chartPoint_chartFamilyArrow D C preservation composition unitCoherence associativity
    comparison symmetry stability square universality dualityNaturality polarizationStability
    compatibility h htor q (cmHarrisComplexEmbedding D C) V U c r _

/-- The complex point of the component whose underlying morphism is the chart
point: equal to the original point, with the chart point as definitional
underlying morphism. -/
def chartPointLift (V : SmallCMLevel D) (U : (XC V).left.Opens) [IsLocallyNoetherian U]
    [ConnectedSpace U] (c : _root_.ConnectedComponents U) (r : RationalPoint ℂ (SC V U c)) :
    RationalPoint ℂ (SC V U c) :=
  Over.homMk (chartPt (chartT V U) (chartArr V U c r) c
      (chartComponent_eq D C preservation composition unitCoherence associativity comparison
        symmetry stability square universality compatibility h dualityNaturality
        polarizationStability htor q V U c r)) (by
    rw [chartPoint_eq]
    exact Over.w r)

omit [Module.Finite ℚ A] in
theorem chartPointLift_eq (V : SmallCMLevel D) (U : (XC V).left.Opens) [IsLocallyNoetherian U]
    [ConnectedSpace U] (c : _root_.ConnectedComponents U) (r : RationalPoint ℂ (SC V U c)) :
    chartPointLift D C preservation composition unitCoherence associativity comparison
      symmetry stability square universality compatibility h dualityNaturality
      polarizationStability htor q V U c r = r :=
  Over.OverMorphism.ext (chartPoint_eq D C preservation composition unitCoherence associativity
    comparison symmetry stability square universality compatibility h dualityNaturality
    polarizationStability htor q V U c r)

/-- A complex point of the component of a chart, as a morphism to the
component scheme of the chart base. -/
abbrev chartPointMap (V : SmallCMLevel D) (U : (XC V).left.Opens) [IsLocallyNoetherian U]
    [ConnectedSpace U] (c : _root_.ConnectedComponents U) (r : RationalPoint ℂ (SC V U c)) :
    Spec (CommRingCat.of ℂ) ⟶ (component (chartT V U) c).obj.left :=
  r.left

/-- The geometric point of the component of a chart given by a complex point. -/
abbrev chartBasePoint (V : SmallCMLevel D) (U : (XC V).left.Opens) [IsLocallyNoetherian U]
    [ConnectedSpace U] (c : _root_.ConnectedComponents U) (r : RationalPoint ℂ (SC V U c)) :
    HarrisGeometricPoint (component (chartT V U) c).obj.left :=
  (HarrisGeometricPoint.identity ℂ).comp
    (chartPointMap D C preservation composition unitCoherence associativity comparison symmetry stability square universality compatibility h dualityNaturality polarizationStability htor q V U c r)

section Local

private local instance (X : Over ComplexBase) : TopologicalSpace (RationalPoint ℂ X) :=
  rationalSchemeTopology ℂ X


local notation "chartCls'" => chartClass D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q

/-- Dual data along a complex point of the component of a chart, chosen as
in the pullback of unpointed classes. -/
def chartDualData (V : SmallCMLevel D) (U : (XC V).left.Opens) [IsLocallyNoetherian U]
    [ConnectedSpace U] (c : _root_.ConnectedComponents U) (r : RationalPoint ℂ (SC V U c)) :
    ∀ Z : PositivePolarizedAction D C preservation composition unitCoherence associativity
      comparison symmetry stability square universality (S := (component (chartT V U) c).obj.left),
    PositivePullbackDualData D C preservation composition unitCoherence associativity
      comparison symmetry stability square universality
      (chartPointMap D C preservation composition unitCoherence associativity comparison symmetry stability square universality compatibility h dualityNaturality polarizationStability htor q V U c r) Z := by
  letI := auxiliaryStarRing D C
  intro Z
  exact Classical.choice ((connected).property.dualExists
    ((Langlands.AbelianScheme.baseChange
      (chartPointMap D C preservation composition unitCoherence associativity comparison symmetry stability square universality compatibility h dualityNaturality polarizationStability htor q V U c r)).obj Z.actionObj.abelianScheme))

/-- The pullback along a complex point of the component of a chart of the
transport of a level datum along a fibre-functor path. -/
def chartFamilyData (V : SmallCMLevel D) (U : (XC V).left.Opens) [IsLocallyNoetherian U]
    [ConnectedSpace U] (c : _root_.ConnectedComponents U) (r₀ : RationalPoint ℂ (SC V U c))
    (X₀ : PositivePolarizedAction D C preservation composition unitCoherence associativity
      comparison symmetry stability square universality (S := (component (chartT V U) c).obj.left))
    (o : letI := auxiliaryStarRing D C
      (PolarizedWeilLevel.levelTower preservation composition unitCoherence associativity
        comparison symmetry stability square universality compatibility h A
        (D.harrisHodgePELForm C) (chartBasePoint D C preservation composition unitCoherence associativity comparison symmetry stability square universality compatibility h dualityNaturality polarizationStability htor q V U c r₀).hom (chartBasePoint D C preservation composition unitCoherence associativity comparison symmetry stability square universality compatibility h dualityNaturality polarizationStability htor q V U c r₀).finiteFibers htor
        (component (chartT V U) c).property.torsionUnits X₀).obj ((hodgeLevelFunctor D C).obj V.obj))
    (r : RationalPoint ℂ (SC V U c))
    (α : fiberFunctor (chartBasePoint D C preservation composition unitCoherence associativity comparison symmetry stability square universality compatibility h dualityNaturality polarizationStability htor q V U c r₀).hom (chartBasePoint D C preservation composition unitCoherence associativity comparison symmetry stability square universality compatibility h dualityNaturality polarizationStability htor q V U c r₀).finiteFibers ≅
      fiberFunctor ((HarrisGeometricPoint.identity ℂ).comp
          (chartPointMap D C preservation composition unitCoherence associativity comparison symmetry stability square universality compatibility h dualityNaturality polarizationStability htor q V U c r)).hom
        ((HarrisGeometricPoint.identity ℂ).comp
          (chartPointMap D C preservation composition unitCoherence associativity comparison symmetry stability square universality compatibility h dualityNaturality polarizationStability htor q V U c r)).finiteFibers) :
    letI : ∀ k : Index (fun _ => True),
        IsFinite (mu (Spec (CommRingCat.of ℂ)) k.val).X.hom := (connected).property.muFinite
    letI : ∀ k : Index (fun _ => True),
        Etale (mu (Spec (CommRingCat.of ℂ)) k.val).X.hom := (connected).property.muEtale
    HarrisLevelData D C preservation composition unitCoherence associativity comparison
      symmetry stability square universality compatibility h
      (HarrisGeometricPoint.identity ℂ).hom (HarrisGeometricPoint.identity ℂ).finiteFibers htor
      (connected).property.torsionUnits V.obj :=
  letI : ∀ k : Index (fun _ => True),
      IsFinite (mu (Spec (CommRingCat.of ℂ)) k.val).X.hom := (connected).property.muFinite
  letI : ∀ k : Index (fun _ => True),
      Etale (mu (Spec (CommRingCat.of ℂ)) k.val).X.hom := (connected).property.muEtale
  levelDataBaseChange D C preservation composition unitCoherence associativity
    comparison symmetry stability square universality dualityNaturality
    polarizationStability (chartPointMap D C preservation composition unitCoherence associativity comparison symmetry stability square universality compatibility h dualityNaturality polarizationStability htor q V U c r) compatibility h
    (HarrisGeometricPoint.identity ℂ).hom (HarrisGeometricPoint.identity ℂ).finiteFibers
    ((HarrisGeometricPoint.identity ℂ).comp
      (chartPointMap D C preservation composition unitCoherence associativity comparison symmetry stability square universality compatibility h dualityNaturality polarizationStability htor q V U c r)).finiteFibers htor
    (component (chartT V U) c).property.torsionUnits (connected).property.torsionUnits
    (chartDualData D C preservation composition unitCoherence associativity comparison
      symmetry stability square universality compatibility h dualityNaturality
      polarizationStability htor q V U c r)
    V.obj
    (HarrisTaylorLieWeilLevel.pointMapRepresentative D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      compatibility h htor (component (chartT V U) c).property.torsionUnits α V.obj ⟨X₀, o⟩)

/-- The Weil frame of the pulled-back datum: the base change of the transport
of a fixed Weil frame. -/
def chartFamilyFrame (V : SmallCMLevel D) (U : (XC V).left.Opens) [IsLocallyNoetherian U]
    [ConnectedSpace U] (c : _root_.ConnectedComponents U) (r₀ : RationalPoint ℂ (SC V U c))
    (X₀ : PositivePolarizedAction D C preservation composition unitCoherence associativity
      comparison symmetry stability square universality (S := (component (chartT V U) c).obj.left))
    (o : letI := auxiliaryStarRing D C
      (PolarizedWeilLevel.levelTower preservation composition unitCoherence associativity
        comparison symmetry stability square universality compatibility h A
        (D.harrisHodgePELForm C) (chartBasePoint D C preservation composition unitCoherence associativity comparison symmetry stability square universality compatibility h dualityNaturality polarizationStability htor q V U c r₀).hom (chartBasePoint D C preservation composition unitCoherence associativity comparison symmetry stability square universality compatibility h dualityNaturality polarizationStability htor q V U c r₀).finiteFibers htor
        (component (chartT V U) c).property.torsionUnits X₀).obj ((hodgeLevelFunctor D C).obj V.obj))
    (ξ₀ : letI := auxiliaryStarRing D C
      Tate.WeilAdelicFrame preservation composition unitCoherence associativity comparison
        symmetry stability X₀.hasDual X₀.geometry X₀.inversePoincare X₀.evaluation
        compatibility X₀.polarization h X₀.actionObj.action A (D.harrisHodgePELForm C)
        (chartBasePoint D C preservation composition unitCoherence associativity comparison symmetry stability square universality compatibility h dualityNaturality polarizationStability htor q V U c r₀).hom)
    (r : RationalPoint ℂ (SC V U c))
    (α : fiberFunctor (chartBasePoint D C preservation composition unitCoherence associativity comparison symmetry stability square universality compatibility h dualityNaturality polarizationStability htor q V U c r₀).hom (chartBasePoint D C preservation composition unitCoherence associativity comparison symmetry stability square universality compatibility h dualityNaturality polarizationStability htor q V U c r₀).finiteFibers ≅
      fiberFunctor ((HarrisGeometricPoint.identity ℂ).comp
          (chartPointMap D C preservation composition unitCoherence associativity comparison symmetry stability square universality compatibility h dualityNaturality polarizationStability htor q V U c r)).hom
        ((HarrisGeometricPoint.identity ℂ).comp
          (chartPointMap D C preservation composition unitCoherence associativity comparison symmetry stability square universality compatibility h dualityNaturality polarizationStability htor q V U c r)).finiteFibers) :
    ComplexWeilFrame D C preservation composition unitCoherence associativity comparison
      symmetry stability square universality compatibility h
      (chartFamilyData D C preservation composition unitCoherence associativity comparison
        symmetry stability square universality compatibility h dualityNaturality
        polarizationStability htor q V U c r₀ X₀ o r α).1 :=
  letI := auxiliaryStarRing D C
  (Tate.weilAdelicFrameBaseChange (chartPointMap D C preservation composition unitCoherence associativity comparison symmetry stability square universality compatibility h dualityNaturality polarizationStability htor q V U c r)
    X₀.actionObj.abelianScheme preservation composition unitCoherence associativity comparison
    symmetry stability universality X₀.hasDual X₀.geometry X₀.inversePoincare
    X₀.evaluation _ _ _ _ compatibility X₀.polarization h X₀.actionObj.action
    A (D.harrisHodgePELForm C) (HarrisGeometricPoint.identity ℂ).hom).symm
    (Tate.weilAdelicFrameTransport preservation composition unitCoherence
      associativity comparison symmetry stability compatibility
      rationalWeilGeometricTransport X₀.hasDual X₀.geometry X₀.inversePoincare
      X₀.evaluation X₀.polarization h X₀.actionObj.action A
      (D.harrisHodgePELForm C) htor (component (chartT V U) c).property.torsionUnits α ξ₀)

set_option backward.isDefEq.respectTransparency false in
include u hpol hreal hR harith in
/-- The period comparison at a complex point of the component of a chart is
the level coordinate of the period class of the pulled-back transported
datum along the chart point. -/
theorem chart_period_family (V : SmallCMLevel D) (U : (XC V).left.Opens)
    [IsLocallyNoetherian U] [ConnectedSpace U] (c : _root_.ConnectedComponents U)
    (r₀ : RationalPoint ℂ (SC V U c))
    (X₀ : PositivePolarizedAction D C preservation composition unitCoherence associativity
      comparison symmetry stability square universality (S := (component (chartT V U) c).obj.left))
    (o : letI := auxiliaryStarRing D C
      (PolarizedWeilLevel.levelTower preservation composition unitCoherence associativity
        comparison symmetry stability square universality compatibility h A
        (D.harrisHodgePELForm C) (chartBasePoint D C preservation composition unitCoherence associativity comparison symmetry stability square universality compatibility h dualityNaturality polarizationStability htor q V U c r₀).hom (chartBasePoint D C preservation composition unitCoherence associativity comparison symmetry stability square universality compatibility h dualityNaturality polarizationStability htor q V U c r₀).finiteFibers htor
        (component (chartT V U) c).property.torsionUnits X₀).obj ((hodgeLevelFunctor D C).obj V.obj))
    (hx : PositiveObjectCondition D C hΦ preservation composition unitCoherence
      associativity comparison symmetry stability square universality
      (D.harrisTaylorReflexStructure C (component (chartT V U) c).obj.hom) X₀)
    (hn : HarrisNumericalWeilLevel.NumericalObjectCondition D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality L
      (component (chartT V U) c).obj.hom X₀)
    (hZ : (chartCls' V (chartT V U) (chartG V U) c).val (chartBasePoint D C preservation composition unitCoherence associativity comparison symmetry stability square universality compatibility h dualityNaturality polarizationStability htor q V U c r₀) =
      HarrisNumericalWeilLevel.classOf D C hΦ preservation composition unitCoherence
        associativity comparison symmetry stability square universality
        (D.harrisTaylorReflexStructure C (component (chartT V U) c).obj.hom)
        compatibility h _ _ htor (component (chartT V U) c).property.torsionUnits
        (component (chartT V U) c).property.pairAdditivity L (component (chartT V U) c).obj.hom ⟨X₀, o⟩ hx hn)
    (ξ₀ : letI := auxiliaryStarRing D C
      Tate.WeilAdelicFrame preservation composition unitCoherence associativity comparison
        symmetry stability X₀.hasDual X₀.geometry X₀.inversePoincare X₀.evaluation
        compatibility X₀.polarization h X₀.actionObj.action A (D.harrisHodgePELForm C)
        (chartBasePoint D C preservation composition unitCoherence associativity comparison symmetry stability square universality compatibility h dualityNaturality polarizationStability htor q V U c r₀).hom)
    (hξ : o.1 = Quotient.mk _ ξ₀)
    (r : RationalPoint ℂ (SC V U c))
    (α : fiberFunctor (chartBasePoint D C preservation composition unitCoherence associativity comparison symmetry stability square universality compatibility h dualityNaturality polarizationStability htor q V U c r₀).hom (chartBasePoint D C preservation composition unitCoherence associativity comparison symmetry stability square universality compatibility h dualityNaturality polarizationStability htor q V U c r₀).finiteFibers ≅
      fiberFunctor ((HarrisGeometricPoint.identity ℂ).comp (chartPointMap D C preservation composition unitCoherence associativity comparison symmetry stability square universality compatibility h dualityNaturality polarizationStability htor q V U c (chartPointLift D C preservation composition unitCoherence associativity comparison symmetry stability square universality compatibility h dualityNaturality polarizationStability htor q V U c r))).hom
        ((HarrisGeometricPoint.identity ℂ).comp (chartPointMap D C preservation composition unitCoherence associativity comparison symmetry stability square universality compatibility h dualityNaturality polarizationStability htor q V U c (chartPointLift D C preservation composition unitCoherence associativity comparison symmetry stability square universality compatibility h dualityNaturality polarizationStability htor q V U c r))).finiteFibers) :
    letI : TopologicalSpace (HarrisRegularFormClasses D) := ⊥
    ∃ hY, cmHarrisPeriodClassEquiv D C preservation composition unitCoherence associativity
          comparison symmetry stability square universality compatibility h u hpol hreal hR
          harith htor V (pointedEquiv V (chartComplexPoint D C preservation composition
            unitCoherence associativity comparison symmetry stability square universality
            compatibility h dualityNaturality polarizationStability htor q V U c r)) =
        HarrisRegularPeriod.periodLevelEquiv D C harith hreal
          (CompactOpenLevel.inverseOpposite V.obj)
          (framePeriodClass D C preservation composition unitCoherence associativity
            comparison symmetry stability square universality compatibility h u hpol hreal
            (CompactOpenLevel.inverseOpposite V.obj).subgroup
            (chartFamilyData D C preservation composition unitCoherence associativity comparison
              symmetry stability square universality compatibility h dualityNaturality
              polarizationStability htor q V U c r₀ X₀ o (chartPointLift D C preservation composition unitCoherence associativity comparison symmetry stability square universality compatibility h dualityNaturality polarizationStability htor q V U c r) α).1 hY
            (chartFamilyFrame D C preservation composition unitCoherence associativity comparison
              symmetry stability square universality compatibility h dualityNaturality
              polarizationStability htor q V U c r₀ X₀ o ξ₀ (chartPointLift D C preservation composition unitCoherence associativity comparison symmetry stability square universality compatibility h dualityNaturality polarizationStability htor q V U c r) α)) := by
  obtain ⟨hY, heq⟩ := cmHarrisPeriodClassEquiv_chart D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality compatibility
    h u hpol hreal hR harith dualityNaturality polarizationStability htor q V (chartT V U)
    (chartG V U) (chartArr V U c r) c
    (chartComponent_eq D C preservation composition unitCoherence associativity comparison
      symmetry stability square universality compatibility h dualityNaturality
      polarizationStability htor q V U c r)
    (chartComplexPoint D C preservation composition unitCoherence associativity comparison
      symmetry stability square universality compatibility h dualityNaturality
      polarizationStability htor q V U c r)
    (overHomeomorph_chartFamily D C preservation composition unitCoherence associativity
      comparison symmetry stability square universality dualityNaturality polarizationStability
      compatibility h htor q (cmHarrisComplexEmbedding D C) V U c r)
    _ X₀ o hx hn hZ α ξ₀ hξ
  exact ⟨hY, heq⟩

attribute [local irreducible] chartPointLift

omit [Module.Finite ℚ A] in
/-- A complex point of the component of a chart lies over the complex
embedding of the CM field. -/
theorem chartPointMap_comp_hom (V : SmallCMLevel D) (U : (XC V).left.Opens)
    [IsLocallyNoetherian U] [ConnectedSpace U] (c : _root_.ConnectedComponents U)
    (r : RationalPoint ℂ (SC V U c)) :
    chartPointMap D C preservation composition unitCoherence associativity comparison symmetry stability square universality compatibility h dualityNaturality polarizationStability htor q V U c r ≫ (component (chartT V U) c).obj.hom = β := by
  have hw : r.left ≫ componentι U.toScheme c ≫ U.ι ≫ (XC V).hom = 𝟙 _ := Over.w r
  change r.left ≫ componentι U.toScheme c ≫ U.ι ≫ (XC V).hom ≫ β = β
  calc r.left ≫ componentι U.toScheme c ≫ U.ι ≫ (XC V).hom ≫ β
      = (r.left ≫ componentι U.toScheme c ≫ U.ι ≫ (XC V).hom) ≫ β := by
        simp only [Category.assoc]
    _ = β := by rw [hw, Category.id_comp]

attribute [local irreducible] componentCMBase

omit [Module.Finite ℚ A] in
/-- The pulled-back frame along a path of a period neighborhood is the Tate
transport of the pulled-back frame at the base point. -/
theorem chartFamilyFrame_transport (V : SmallCMLevel D) (U : (XC V).left.Opens)
    [IsLocallyNoetherian U] [ConnectedSpace U] (c : _root_.ConnectedComponents U)
    (r₀ : RationalPoint ℂ (SC V U c))
    (X₀ : PositivePolarizedAction D C preservation composition unitCoherence associativity
      comparison symmetry stability square universality (S := (component (chartT V U) c).obj.left))
    (o : letI := auxiliaryStarRing D C
      (PolarizedWeilLevel.levelTower preservation composition unitCoherence associativity
        comparison symmetry stability square universality compatibility h A
        (D.harrisHodgePELForm C) (chartBasePoint D C preservation composition unitCoherence associativity comparison symmetry stability square universality compatibility h dualityNaturality polarizationStability htor q V U c r₀).hom (chartBasePoint D C preservation composition unitCoherence associativity comparison symmetry stability square universality compatibility h dualityNaturality polarizationStability htor q V U c r₀).finiteFibers htor
        (component (chartT V U) c).property.torsionUnits X₀).obj ((hodgeLevelFunctor D C).obj V.obj))
    (ξ₀ : letI := auxiliaryStarRing D C
      Tate.WeilAdelicFrame preservation composition unitCoherence associativity comparison
        symmetry stability X₀.hasDual X₀.geometry X₀.inversePoincare X₀.evaluation
        compatibility X₀.polarization h X₀.actionObj.action A (D.harrisHodgePELForm C)
        (chartBasePoint D C preservation composition unitCoherence associativity comparison symmetry stability square universality compatibility h dualityNaturality polarizationStability htor q V U c r₀).hom)
    (N : letI := auxiliaryStarRing D C
      ComplexPeriodNeighborhood (S := SC V U c) X₀.actionObj.abelianScheme u r₀)
    {d : ℕ} [IsAffine (SC V U c).left] (hS : SmoothOfRelativeDimension d (SC V U c).hom)
    (qq : N.neighborhood) (γ : Path ⟨r₀, N.mem⟩ qq)
    (z : Global.FiniteAdeles ℚ ⊗[ℚ] A) :
    (chartFamilyFrame D C preservation composition unitCoherence associativity comparison symmetry stability square universality compatibility h dualityNaturality polarizationStability htor q V U c r₀ X₀ o ξ₀ qq.val
        (N.identityPath hS (q := ⟨r₀, N.mem⟩) (r := qq) γ (HarrisGeometricPoint.mk ℂ r₀.left).finiteFibers
          (HarrisGeometricPoint.mk ℂ qq.val.left).finiteFibers
          (chartBasePoint D C preservation composition unitCoherence associativity comparison symmetry stability square universality compatibility h dualityNaturality polarizationStability htor q V U c r₀).finiteFibers
          ((HarrisGeometricPoint.identity ℂ).comp (chartPointMap D C preservation composition unitCoherence associativity comparison symmetry stability square universality compatibility h dualityNaturality polarizationStability htor q V U c qq.val)).finiteFibers)).1 z =
      N.rationalTateTransport htor (component (chartT V U) c).property.torsionUnits hS
        (q := ⟨r₀, N.mem⟩) (r := qq) γ
        (HarrisGeometricPoint.mk ℂ r₀.left).finiteFibers
        (HarrisGeometricPoint.mk ℂ qq.val.left).finiteFibers
        (chartBasePoint D C preservation composition unitCoherence associativity comparison symmetry stability square universality compatibility h dualityNaturality polarizationStability htor q V U c r₀).finiteFibers
        ((HarrisGeometricPoint.identity ℂ).comp (chartPointMap D C preservation composition unitCoherence associativity comparison symmetry stability square universality compatibility h dualityNaturality polarizationStability htor q V U c qq.val)).finiteFibers
        ((chartFamilyFrame D C preservation composition unitCoherence associativity comparison symmetry stability square universality compatibility h dualityNaturality polarizationStability htor q V U c r₀ X₀ o ξ₀ r₀ (Iso.refl _)).1 z) := by
  let := auxiliaryStarRing D C
  rw [ComplexPeriodNeighborhood.rationalTateTransport_eq]
  show (GroupScheme.Tate.rationalBaseChange qq.val.left X₀.actionObj.abelianScheme.toGrp
        (Over.mk (𝟙 _)) (fun _ => True)).symm
      (Tate.rationalTransport htor X₀.actionObj.abelianScheme (fun _ => True) _ _ (ξ₀.1 z)) =
    (GroupScheme.Tate.rationalBaseChange qq.val.left X₀.actionObj.abelianScheme.toGrp
        (Over.mk (𝟙 _)) (fun _ => True)).symm
      (Tate.rationalTransport htor X₀.actionObj.abelianScheme (fun _ => True) _ _
        ((GroupScheme.Tate.rationalBaseChange r₀.left X₀.actionObj.abelianScheme.toGrp
          (Over.mk (𝟙 _)) (fun _ => True))
          ((GroupScheme.Tate.rationalBaseChange r₀.left X₀.actionObj.abelianScheme.toGrp
            (Over.mk (𝟙 _)) (fun _ => True)).symm
            (Tate.rationalTransport htor X₀.actionObj.abelianScheme (fun _ => True) _
              (Iso.refl _) (ξ₀.1 z)))))
  rw [LinearEquiv.apply_symm_apply, Tate.rationalTransport_refl]
  rfl


/-- The fibre-functor path along a path of a period neighborhood from the
base point, at the identity-test presentations of its endpoints. -/
def chartPath (V : SmallCMLevel D) (U : (XC V).left.Opens)
    [IsLocallyNoetherian U] [ConnectedSpace U] (c : _root_.ConnectedComponents U)
    (r₀ : RationalPoint ℂ (SC V U c))
    (X₀ : PositivePolarizedAction D C preservation composition unitCoherence associativity comparison symmetry stability square universality (S := (component (chartT V U) c).obj.left))
    (N : letI := auxiliaryStarRing D C
      ComplexPeriodNeighborhood (S := SC V U c) X₀.actionObj.abelianScheme u r₀)
    {d : ℕ} [IsAffine (SC V U c).left] (hS : SmoothOfRelativeDimension d (SC V U c).hom)
    (qq : N.neighborhood) (γ : Path ⟨r₀, N.mem⟩ qq) :
    fiberFunctor (chartBasePoint D C preservation composition unitCoherence associativity comparison symmetry stability square universality compatibility h dualityNaturality polarizationStability htor q V U c r₀).hom
        (chartBasePoint D C preservation composition unitCoherence associativity comparison symmetry stability square universality compatibility h dualityNaturality polarizationStability htor q V U c r₀).finiteFibers ≅
      fiberFunctor ((HarrisGeometricPoint.identity ℂ).comp
          (chartPointMap D C preservation composition unitCoherence associativity comparison symmetry stability square universality compatibility h dualityNaturality polarizationStability htor q V U c qq.val)).hom
        ((HarrisGeometricPoint.identity ℂ).comp
          (chartPointMap D C preservation composition unitCoherence associativity comparison symmetry stability square universality compatibility h dualityNaturality polarizationStability htor q V U c qq.val)).finiteFibers :=
  N.identityPath hS (q := ⟨r₀, N.mem⟩) (r := qq) γ
    (HarrisGeometricPoint.mk ℂ r₀.left).finiteFibers
    (HarrisGeometricPoint.mk ℂ qq.val.left).finiteFibers
    (chartBasePoint D C preservation composition unitCoherence associativity comparison symmetry stability square universality compatibility h dualityNaturality polarizationStability htor q V U c r₀).finiteFibers
    ((HarrisGeometricPoint.identity ℂ).comp (chartPointMap D C preservation composition unitCoherence associativity comparison symmetry stability square universality compatibility h dualityNaturality polarizationStability htor q V U c qq.val)).finiteFibers

/-- The point of a period neighborhood with the chart point of its complex
point as underlying morphism. -/
abbrev chartNeighborhoodLift (V : SmallCMLevel D) (U : (XC V).left.Opens)
    [IsLocallyNoetherian U] [ConnectedSpace U] (c : _root_.ConnectedComponents U)
    (r₀ : RationalPoint ℂ (SC V U c))
    (X₀ : PositivePolarizedAction D C preservation composition unitCoherence associativity comparison symmetry stability square universality (S := (component (chartT V U) c).obj.left))
    (N : letI := auxiliaryStarRing D C
      ComplexPeriodNeighborhood (S := SC V U c) X₀.actionObj.abelianScheme u r₀)
    (qq : N.neighborhood) : N.neighborhood :=
  ⟨chartPointLift D C preservation composition unitCoherence associativity comparison symmetry stability square universality compatibility h dualityNaturality polarizationStability htor q V U c qq.val, by rw [chartPointLift_eq]; exact qq.2⟩


omit [Module.Finite ℚ A] in
/-- The lifted point of a period neighborhood is the original point. -/
theorem chartNeighborhoodLift_eq (V : SmallCMLevel D) (U : (XC V).left.Opens)
    [IsLocallyNoetherian U] [ConnectedSpace U] (c : _root_.ConnectedComponents U)
    (r₀ : RationalPoint ℂ (SC V U c))
    (X₀ : PositivePolarizedAction D C preservation composition unitCoherence associativity comparison symmetry stability square universality (S := (component (chartT V U) c).obj.left))
    (N : letI := auxiliaryStarRing D C
      ComplexPeriodNeighborhood (S := SC V U c) X₀.actionObj.abelianScheme u r₀)
    (qq : N.neighborhood) :
    chartNeighborhoodLift D C preservation composition unitCoherence associativity comparison symmetry stability square universality compatibility h u dualityNaturality polarizationStability htor q V U c r₀ X₀ N qq = qq :=
  Subtype.ext (chartPointLift_eq D C preservation composition unitCoherence associativity comparison symmetry stability square universality compatibility h dualityNaturality polarizationStability htor q V U c qq.val)

omit [Module.Finite ℚ A] in
/-- `chartFamilyFrame_transport` for the path `chartPath`. -/
theorem chartFamilyFrame_transport_path (V : SmallCMLevel D) (U : (XC V).left.Opens)
    [IsLocallyNoetherian U] [ConnectedSpace U] (c : _root_.ConnectedComponents U)
    (r₀ : RationalPoint ℂ (SC V U c))
    (X₀ : PositivePolarizedAction D C preservation composition unitCoherence associativity comparison symmetry stability square universality (S := (component (chartT V U) c).obj.left))
    (o : letI := auxiliaryStarRing D C
      (PolarizedWeilLevel.levelTower preservation composition unitCoherence associativity
        comparison symmetry stability square universality compatibility h A
        (D.harrisHodgePELForm C) (chartBasePoint D C preservation composition unitCoherence associativity comparison symmetry stability square universality compatibility h dualityNaturality polarizationStability htor q V U c r₀).hom
        (chartBasePoint D C preservation composition unitCoherence associativity comparison symmetry stability square universality compatibility h dualityNaturality polarizationStability htor q V U c r₀).finiteFibers htor
        (component (chartT V U) c).property.torsionUnits X₀).obj ((hodgeLevelFunctor D C).obj V.obj))
    (ξ₀ : letI := auxiliaryStarRing D C
      Tate.WeilAdelicFrame preservation composition unitCoherence associativity comparison
        symmetry stability X₀.hasDual X₀.geometry X₀.inversePoincare X₀.evaluation
        compatibility X₀.polarization h X₀.actionObj.action A (D.harrisHodgePELForm C)
        (chartBasePoint D C preservation composition unitCoherence associativity comparison symmetry stability square universality compatibility h dualityNaturality polarizationStability htor q V U c r₀).hom)
    (N : letI := auxiliaryStarRing D C
      ComplexPeriodNeighborhood (S := SC V U c) X₀.actionObj.abelianScheme u r₀)
    {d : ℕ} [IsAffine (SC V U c).left] (hS : SmoothOfRelativeDimension d (SC V U c).hom)
    (qq : N.neighborhood) (γ : Path ⟨r₀, N.mem⟩ qq)
    (z : Global.FiniteAdeles ℚ ⊗[ℚ] A) :
    (chartFamilyFrame D C preservation composition unitCoherence associativity comparison symmetry stability square universality compatibility h dualityNaturality polarizationStability htor q V U c r₀ X₀ o ξ₀ qq.val
        (chartPath D C preservation composition unitCoherence associativity comparison symmetry stability square universality compatibility h u dualityNaturality polarizationStability htor q V U c r₀ X₀ N hS qq γ)).1 z =
      N.rationalTateTransport htor (component (chartT V U) c).property.torsionUnits hS (q := ⟨r₀, N.mem⟩) (r := qq) γ
        (HarrisGeometricPoint.mk ℂ r₀.left).finiteFibers
        (HarrisGeometricPoint.mk ℂ qq.val.left).finiteFibers
        (chartBasePoint D C preservation composition unitCoherence associativity comparison symmetry stability square universality compatibility h dualityNaturality polarizationStability htor q V U c r₀).finiteFibers
        ((HarrisGeometricPoint.identity ℂ).comp (chartPointMap D C preservation composition unitCoherence associativity comparison symmetry stability square universality compatibility h dualityNaturality polarizationStability htor q V U c qq.val)).finiteFibers
        ((chartFamilyFrame D C preservation composition unitCoherence associativity comparison symmetry stability square universality compatibility h dualityNaturality polarizationStability htor q V U c r₀ X₀ o ξ₀ r₀ (Iso.refl (fiberFunctor (chartBasePoint D C preservation composition unitCoherence associativity comparison symmetry stability square universality compatibility h dualityNaturality polarizationStability htor q V U c r₀).hom (chartBasePoint D C preservation composition unitCoherence associativity comparison symmetry stability square universality compatibility h dualityNaturality polarizationStability htor q V U c r₀).finiteFibers))).1 z) :=
  chartFamilyFrame_transport D C preservation composition unitCoherence associativity comparison symmetry stability square universality compatibility h u dualityNaturality polarizationStability htor q V U c r₀ X₀ o ξ₀ N hS qq γ z

attribute [local irreducible] chartPath

omit [IsCMField F] [IsScalarTower ℚ F A] [Module.Finite ℚ A] in
/-- Normalized forms along a path of a period neighborhood, for polarized
complex actions on its fibres with Weil frames related by the rational Tate
transport: for the Riemann form of the target action, the normalized form of
the transported regular frame is a rational multiple of the normalized form of
the source frame. -/
theorem exists_rat_normalizedForm_transport (X Y : PositivePolarizedAction D C preservation composition unitCoherence associativity comparison symmetry stability square universality (S := ComplexBase)) (ηX : ComplexWeilFrame D C preservation composition unitCoherence associativity comparison symmetry stability square universality compatibility h X) (ηY : ComplexWeilFrame D C preservation composition unitCoherence associativity comparison symmetry stability square universality compatibility h Y)
    {S : Over ComplexBase} {A₀ : AbelianScheme S.left} {p₀ : RationalPoint ℂ S}
    (N : ComplexPeriodNeighborhood A₀ u p₀)
    (hu : ∀ n : GroupScheme.Tate.Index (fun _ : ℕ => True), IsUnit (n.val : Γ(S.left, ⊤)))
    {d : ℕ} [IsAffine S.left] (hS : SmoothOfRelativeDimension d S.hom)
    (i : A →ₐ[ℚ] End0 A₀) {q₁ q₂ : N.neighborhood} (γ : Path q₁ q₂)
    (hq : ∀ Z : Cover S.left, Finite (Fiber q₁.val.left Z))
    (hr : ∀ Z : Cover S.left, Finite (Fiber q₂.val.left Z))
    (hq' : ∀ Z : Cover S.left, Finite (Fiber (𝟙 _ ≫ q₁.val.left) Z))
    (hr' : ∀ Z : Cover S.left, Finite (Fiber (𝟙 _ ≫ q₂.val.left) Z))
    (eX : letI := auxiliaryStarRing D C
      X.actionObj.abelianScheme = complexAbelianFiber A₀ q₁.val)
    (eY : letI := auxiliaryStarRing D C
      Y.actionObj.abelianScheme = complexAbelianFiber A₀ q₂.val)
    (hXi : letI := auxiliaryStarRing D C
      HEq X.actionObj.action (N.fiberAction i q₁))
    (hYi : letI := auxiliaryStarRing D C
      HEq Y.actionObj.action (N.fiberAction i q₂))
    (fN : u.RegularPeriodFrame (N.fiberAction i q₁))
    (ΩX : ComplexRiemannForm (u.obj (complexAbelianFiber A₀ q₁.val)).periodLattice)
    (hΩX : HEq ΩX (polarizationRiemannForm D C preservation composition unitCoherence associativity comparison symmetry stability square universality u hpol X))
    (ηXN : letI := Shimura.PEL.scalarExtensionAlgebraModule A A (Global.FiniteAdeles ℚ)
      Tate.AdelicFrame (complexAbelianFiber A₀ q₁.val) h (N.fiberAction i q₁)
        (Global.FiniteAdeles ℚ ⊗[ℚ] A) (𝟙 ComplexBase))
    (hηX : letI := auxiliaryStarRing D C
      ∀ z, HEq (ηX.1 z) (ηXN z))
    (hη : letI := auxiliaryStarRing D C
      ∀ z, HEq (ηY.1 z) (N.rationalTateTransport htor hu hS γ hq hr hq' hr' (ηXN z))) :
    letI := auxiliaryStarRing D C
    ∃ (ΩY : ComplexRiemannForm (u.obj (complexAbelianFiber A₀ q₂.val)).periodLattice) (r : ℚ),
      ∀ a a' : A,
      u.normalizedRegularForm (N.fiberAction i q₂) (N.transportedFrame i q₁ q₂ fN) ΩY a a' =
        r * u.normalizedRegularForm (N.fiberAction i q₁) fN ΩX a a' := by
  let := auxiliaryStarRing D C
  rcases X with ⟨⟨BX, iX⟩, _, _, _, _, _, _, _, _, _⟩
  rcases Y with ⟨⟨BY, iY⟩, _, _, _, _, _, _, _, _, _⟩
  obtain rfl : BX = complexAbelianFiber A₀ q₁.val := eX
  obtain rfl : BY = complexAbelianFiber A₀ q₂.val := eY
  obtain rfl : iX = N.fiberAction i q₁ := eq_of_heq hXi
  obtain rfl : iY = N.fiberAction i q₂ := eq_of_heq hYi
  obtain rfl := eq_of_heq hΩX
  obtain rfl : ηXN = ηX.1 := LinearEquiv.ext fun z => (eq_of_heq (hηX z)).symm
  exact ⟨_, exists_rat_normalizedForm_of_frameUnit D C preservation composition unitCoherence associativity comparison symmetry stability square universality compatibility h u hpol _ _ ηX ηY fN
    (N.transportedFrame i q₁ q₂ fN)
    (N.periodFrameUnit_rationalTateTransport htor hu hS h i γ hq hr hq' hr' fN ηX.1 ηY.1
      fun z => eq_of_heq (hη z))⟩

set_option maxRecDepth 4000 in
omit [IsCMField F] in
include hreal in
/-- Variation of the period class along a path of a period neighborhood, for
polarized complex actions on its fibres with Weil frames related by the
rational Tate transport. -/
theorem framePeriodClass_variation_transport (K : Subgroup D.rationalInvolution.FiniteAdelicPoints)
    (X Y : PositivePolarizedAction D C preservation composition unitCoherence associativity comparison symmetry stability square universality (S := ComplexBase))
    (hY : PositiveObjectCondition D C hΦ preservation composition unitCoherence associativity comparison symmetry stability square universality (D.harrisTaylorReflexStructure C β) Y)
    (ηX : ComplexWeilFrame D C preservation composition unitCoherence associativity comparison symmetry stability square universality compatibility h X) (ηY : ComplexWeilFrame D C preservation composition unitCoherence associativity comparison symmetry stability square universality compatibility h Y)
    {S : Over ComplexBase} {A₀ : AbelianScheme S.left} {p₀ : RationalPoint ℂ S}
    (N : ComplexPeriodNeighborhood A₀ u p₀)
    (hu : ∀ n : GroupScheme.Tate.Index (fun _ : ℕ => True), IsUnit (n.val : Γ(S.left, ⊤)))
    {d : ℕ} [IsAffine S.left] (hS : SmoothOfRelativeDimension d S.hom)
    (i : A →ₐ[ℚ] End0 A₀) {q₁ q₂ : N.neighborhood} (γ : Path q₁ q₂)
    (hq : ∀ Z : Cover S.left, Finite (Fiber q₁.val.left Z))
    (hr : ∀ Z : Cover S.left, Finite (Fiber q₂.val.left Z))
    (hq' : ∀ Z : Cover S.left, Finite (Fiber (𝟙 _ ≫ q₁.val.left) Z))
    (hr' : ∀ Z : Cover S.left, Finite (Fiber (𝟙 _ ≫ q₂.val.left) Z))
    (eX : letI := auxiliaryStarRing D C
      X.actionObj.abelianScheme = complexAbelianFiber A₀ q₁.val)
    (eY : letI := auxiliaryStarRing D C
      Y.actionObj.abelianScheme = complexAbelianFiber A₀ q₂.val)
    (hXi : letI := auxiliaryStarRing D C
      HEq X.actionObj.action (N.fiberAction i q₁))
    (hYi : letI := auxiliaryStarRing D C
      HEq Y.actionObj.action (N.fiberAction i q₂))
    (fN : u.RegularPeriodFrame (N.fiberAction i q₁))
    (ΩX : ComplexRiemannForm (u.obj (complexAbelianFiber A₀ q₁.val)).periodLattice)
    (hΩX : HEq ΩX (polarizationRiemannForm D C preservation composition unitCoherence associativity comparison symmetry stability square universality u hpol X))
    (ηXN : letI := Shimura.PEL.scalarExtensionAlgebraModule A A (Global.FiniteAdeles ℚ)
      Tate.AdelicFrame (complexAbelianFiber A₀ q₁.val) h (N.fiberAction i q₁)
        (Global.FiniteAdeles ℚ ⊗[ℚ] A) (𝟙 ComplexBase))
    (hηX : letI := auxiliaryStarRing D C
      ∀ z, HEq (ηX.1 z) (ηXN z))
    (hη : letI := auxiliaryStarRing D C
      ∀ z, HEq (ηY.1 z) (N.rationalTateTransport htor hu hS γ hq hr hq' hr' (ηXN z)))
    (x : HarrisRegularPeriod D C)
    (hx : letI := auxiliaryStarRing D C
      IsWeilFramePeriod D C u (N.fiberAction i q₁) h fN ΩX ηXN x)
    (hv : letI := auxiliaryStarRing D C
      0 < (u.normalizedRegularForm (N.fiberAction i q₁) fN ΩX).baseChange ℝ 1
        (1 * Langlands.Shimura.RegularHodge.conjugateHom
          (u.realRegularPeriodHom (N.fiberAction i q₂) (N.transportedFrame i q₁ q₂ fN))
          Complex.I)) :
    letI := auxiliaryStarRing D C
    ∃ y : HarrisRegularPeriod D C,
      framePeriodClass D C preservation composition unitCoherence associativity comparison symmetry stability square universality compatibility h u hpol hreal K Y hY ηY =
        HarrisRegularPeriod.classOf D C K y ∧
      y.frame = x.frame ∧
      y.hodge.hom = Langlands.Shimura.RegularHodge.conjugateHom
        (u.realRegularPeriodHom (N.fiberAction i q₂) (N.transportedFrame i q₁ q₂ fN)) ∧
      ∃ r : ℚ, 0 < r ∧ ∀ a a' : A,
        regularFormTwist (D.harrisHodgePELForm C) y.form.unit a a' =
          r * regularFormTwist (D.harrisHodgePELForm C) x.form.unit a a' := by
  let := auxiliaryStarRing D C
  rcases X with ⟨⟨BX, iX⟩, _, _, _, _, _, _, _, _, _⟩
  rcases Y with ⟨⟨BY, iY⟩, _, _, _, _, _, _, _, _, _⟩
  obtain rfl : BX = complexAbelianFiber A₀ q₁.val := eX
  obtain rfl : BY = complexAbelianFiber A₀ q₂.val := eY
  obtain rfl : iX = N.fiberAction i q₁ := eq_of_heq hXi
  obtain rfl : iY = N.fiberAction i q₂ := eq_of_heq hYi
  obtain rfl := eq_of_heq hΩX
  obtain rfl : ηXN = ηX.1 := LinearEquiv.ext fun z => (eq_of_heq (hηX z)).symm
  exact framePeriodClass_variation D C preservation composition unitCoherence associativity comparison symmetry stability square universality compatibility h u hpol hreal K _ _ hY ηX ηY fN
    (N.transportedFrame i q₁ q₂ fN)
    (N.periodFrameUnit_rationalTateTransport htor hu hS h i γ hq hr hq' hr' fN ηX.1 ηY.1 fun z => eq_of_heq (hη z))
    x hx 1 hv

omit [IsCMField F] in
include hreal in
/-- A polarized complex action on a fibre of a period neighborhood, with the
fibre action and a Weil frame, has a regular period for some regular frame of
the fibre action, its Riemann form and its Weil frame. -/
theorem exists_weilFramePeriod_transport (X : PositivePolarizedAction D C preservation composition unitCoherence associativity comparison symmetry stability square universality (S := ComplexBase))
    (hX : PositiveObjectCondition D C hΦ preservation composition unitCoherence associativity comparison symmetry stability square universality (D.harrisTaylorReflexStructure C β) X) (ηX : ComplexWeilFrame D C preservation composition unitCoherence associativity comparison symmetry stability square universality compatibility h X)
    {S : Over ComplexBase} {A₀ : AbelianScheme S.left} {p₀ : RationalPoint ℂ S}
    (N : ComplexPeriodNeighborhood A₀ u p₀) (i : A →ₐ[ℚ] End0 A₀) (q₁ : N.neighborhood)
    (eX : letI := auxiliaryStarRing D C
      X.actionObj.abelianScheme = complexAbelianFiber A₀ q₁.val)
    (hXi : letI := auxiliaryStarRing D C
      HEq X.actionObj.action (N.fiberAction i q₁))
    (ηXN : letI := Shimura.PEL.scalarExtensionAlgebraModule A A (Global.FiniteAdeles ℚ)
      Tate.AdelicFrame (complexAbelianFiber A₀ q₁.val) h (N.fiberAction i q₁)
        (Global.FiniteAdeles ℚ ⊗[ℚ] A) (𝟙 ComplexBase))
    (hηX : letI := auxiliaryStarRing D C
      ∀ z, HEq (ηX.1 z) (ηXN z)) :
    letI := auxiliaryStarRing D C
    ∃ (fN : u.RegularPeriodFrame (N.fiberAction i q₁))
      (ΩX : ComplexRiemannForm (u.obj (complexAbelianFiber A₀ q₁.val)).periodLattice)
      (x : HarrisRegularPeriod D C),
      HEq ΩX (polarizationRiemannForm D C preservation composition unitCoherence associativity comparison symmetry stability square universality u hpol X) ∧
      IsWeilFramePeriod D C u (N.fiberAction i q₁) h fN ΩX ηXN x := by
  let := auxiliaryStarRing D C
  rcases X with ⟨⟨BX, iX⟩, _, _, _, _, _, _, _, _, _⟩
  obtain rfl : BX = complexAbelianFiber A₀ q₁.val := eX
  obtain rfl : iX = N.fiberAction i q₁ := eq_of_heq hXi
  obtain rfl : ηXN = ηX.1 := LinearEquiv.ext fun z => (eq_of_heq (hηX z)).symm
  obtain ⟨x, hx⟩ := exists_regularFramePeriod D C preservation composition unitCoherence associativity comparison symmetry stability square universality compatibility h u hpol hreal _ hX ηX
    (weilRegularFrame D C preservation composition unitCoherence associativity comparison symmetry stability square universality compatibility h u _ ηX)
  exact ⟨_, _, x, HEq.rfl, hx⟩

omit [Module.Finite ℚ A] in
set_option maxHeartbeats 800000 in
/-- The pulled-back datum at the base point of a period neighborhood of a
chart, as a polarized complex action on the base fibre with the fibre action;
its Weil frame is the pulled-back frame, presented on the base fibre. -/
theorem chart_base_data (V : SmallCMLevel D) (U : (XC V).left.Opens)
    [IsLocallyNoetherian U] [ConnectedSpace U] (c : _root_.ConnectedComponents U)
    (r₀ : RationalPoint ℂ (SC V U c))
    (X₀ : PositivePolarizedAction D C preservation composition unitCoherence associativity comparison symmetry stability square universality (S := (component (chartT V U) c).obj.left))
    (o : letI := auxiliaryStarRing D C
      (PolarizedWeilLevel.levelTower preservation composition unitCoherence associativity
        comparison symmetry stability square universality compatibility h A
        (D.harrisHodgePELForm C) (chartBasePoint D C preservation composition unitCoherence associativity comparison symmetry stability square universality compatibility h dualityNaturality polarizationStability htor q V U c r₀).hom
        (chartBasePoint D C preservation composition unitCoherence associativity comparison symmetry stability square universality compatibility h dualityNaturality polarizationStability htor q V U c r₀).finiteFibers htor
        (component (chartT V U) c).property.torsionUnits X₀).obj ((hodgeLevelFunctor D C).obj V.obj))
    (hx : PositiveObjectCondition D C hΦ preservation composition unitCoherence associativity comparison symmetry stability square universality
      (D.harrisTaylorReflexStructure C (component (chartT V U) c).obj.hom) X₀)
    (ξ₀ : letI := auxiliaryStarRing D C
      Tate.WeilAdelicFrame preservation composition unitCoherence associativity comparison
        symmetry stability X₀.hasDual X₀.geometry X₀.inversePoincare X₀.evaluation
        compatibility X₀.polarization h X₀.actionObj.action A (D.harrisHodgePELForm C)
        (chartBasePoint D C preservation composition unitCoherence associativity comparison symmetry stability square universality compatibility h dualityNaturality polarizationStability htor q V U c r₀).hom)
    (N : letI := auxiliaryStarRing D C
      ComplexPeriodNeighborhood (S := SC V U c) X₀.actionObj.abelianScheme u r₀) :
    letI := auxiliaryStarRing D C
    ∃ (X : PositivePolarizedAction D C preservation composition unitCoherence associativity comparison symmetry stability square universality (S := ComplexBase)) (ηX : ComplexWeilFrame D C preservation composition unitCoherence associativity comparison symmetry stability square universality compatibility h X)
      (_ : PositiveObjectCondition D C hΦ preservation composition unitCoherence associativity comparison symmetry stability square universality (D.harrisTaylorReflexStructure C β) X)
      (_ : X.actionObj.abelianScheme =
        complexAbelianFiber X₀.actionObj.abelianScheme (⟨r₀, N.mem⟩ : N.neighborhood).val)
      (ηB : letI := auxiliaryStarRing D C
        letI := Shimura.PEL.scalarExtensionAlgebraModule A A (Global.FiniteAdeles ℚ)
        Tate.AdelicFrame (complexAbelianFiber (S := SC V U c) X₀.actionObj.abelianScheme
          (⟨r₀, N.mem⟩ : N.neighborhood).val) h
          (N.fiberAction X₀.actionObj.action ⟨r₀, N.mem⟩) (Global.FiniteAdeles ℚ ⊗[ℚ] A)
          (𝟙 ComplexBase)),
      HEq X.actionObj.action (N.fiberAction X₀.actionObj.action ⟨r₀, N.mem⟩) ∧
      (∀ z, HEq (ηX.1 z) (ηB z)) ∧
      ∀ z, ηB z = (chartFamilyFrame D C preservation composition unitCoherence associativity comparison symmetry stability square universality compatibility h dualityNaturality polarizationStability htor q V U c r₀ X₀ o ξ₀ r₀ (Iso.refl (fiberFunctor (chartBasePoint D C preservation composition unitCoherence associativity comparison symmetry stability square universality compatibility h dualityNaturality polarizationStability htor q V U c r₀).hom (chartBasePoint D C preservation composition unitCoherence associativity comparison symmetry stability square universality compatibility h dualityNaturality polarizationStability htor q V U c r₀).finiteFibers))).1 z := by
  let := auxiliaryStarRing D C
  have : ∀ k : Index (fun _ => True),
      IsFinite (mu (Spec (CommRingCat.of ℂ)) k.val).X.hom := (connected).property.muFinite
  have : ∀ k : Index (fun _ => True),
      Etale (mu (Spec (CommRingCat.of ℂ)) k.val).X.hom := (connected).property.muEtale
  have h1 := levelDataBaseChange_objectCondition D C preservation composition unitCoherence associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability (chartPointMap D C preservation composition unitCoherence associativity comparison symmetry stability square universality compatibility h dualityNaturality polarizationStability htor q V U c r₀) compatibility h
    (HarrisGeometricPoint.identity ℂ).hom (HarrisGeometricPoint.identity ℂ).finiteFibers
    ((HarrisGeometricPoint.identity ℂ).comp (chartPointMap D C preservation composition unitCoherence associativity comparison symmetry stability square universality compatibility h dualityNaturality polarizationStability htor q V U c r₀)).finiteFibers htor
    (component (chartT V U) c).property.torsionUnits (connected).property.torsionUnits
    (chartDualData D C preservation composition unitCoherence associativity comparison symmetry stability square universality compatibility h dualityNaturality polarizationStability htor q V U c r₀) (component (chartT V U) c).obj.hom (component (chartT V U) c).property.lieNaturality
    (HarrisTaylorLieWeilLevel.pointMapRepresentative D C preservation composition unitCoherence associativity comparison symmetry stability square universality compatibility h htor
      (component (chartT V U) c).property.torsionUnits (Iso.refl (fiberFunctor (chartBasePoint D C preservation composition unitCoherence associativity comparison symmetry stability square universality compatibility h dualityNaturality polarizationStability htor q V U c r₀).hom (chartBasePoint D C preservation composition unitCoherence associativity comparison symmetry stability square universality compatibility h dualityNaturality polarizationStability htor q V U c r₀).finiteFibers)) V.obj ⟨X₀, o⟩) hx
  rw [chartPointMap_comp_hom D C preservation composition unitCoherence associativity comparison symmetry stability square universality compatibility h dualityNaturality polarizationStability htor q V U c r₀] at h1
  exact ⟨_, chartFamilyFrame D C preservation composition unitCoherence associativity comparison symmetry stability square universality compatibility h dualityNaturality polarizationStability htor q V U c r₀ X₀ o ξ₀ r₀ (Iso.refl (fiberFunctor (chartBasePoint D C preservation composition unitCoherence associativity comparison symmetry stability square universality compatibility h dualityNaturality polarizationStability htor q V U c r₀).hom (chartBasePoint D C preservation composition unitCoherence associativity comparison symmetry stability square universality compatibility h dualityNaturality polarizationStability htor q V U c r₀).finiteFibers)), h1, rfl, (chartFamilyFrame D C preservation composition unitCoherence associativity comparison symmetry stability square universality compatibility h dualityNaturality polarizationStability htor q V U c r₀ X₀ o ξ₀ r₀ (Iso.refl (fiberFunctor (chartBasePoint D C preservation composition unitCoherence associativity comparison symmetry stability square universality compatibility h dualityNaturality polarizationStability htor q V U c r₀).hom (chartBasePoint D C preservation composition unitCoherence associativity comparison symmetry stability square universality compatibility h dualityNaturality polarizationStability htor q V U c r₀).finiteFibers))).1, HEq.rfl, fun _ => HEq.rfl, fun _ => rfl⟩

set_option maxHeartbeats 800000 in
include u hpol hreal hR harith in
/-- The pulled-back datum at a point of a period neighborhood of a chart,
along a path from the base point: a polarized complex action on the fibre
with the fibre action, whose Weil frame is the Tate transport of the base
frame and whose period class gives the period comparison at the point. -/
theorem chart_point_data (V : SmallCMLevel D) (U : (XC V).left.Opens)
    [IsLocallyNoetherian U] [ConnectedSpace U] (c : _root_.ConnectedComponents U)
    (r₀ : RationalPoint ℂ (SC V U c))
    (X₀ : PositivePolarizedAction D C preservation composition unitCoherence associativity comparison symmetry stability square universality (S := (component (chartT V U) c).obj.left))
    (o : letI := auxiliaryStarRing D C
      (PolarizedWeilLevel.levelTower preservation composition unitCoherence associativity
        comparison symmetry stability square universality compatibility h A
        (D.harrisHodgePELForm C) (chartBasePoint D C preservation composition unitCoherence associativity comparison symmetry stability square universality compatibility h dualityNaturality polarizationStability htor q V U c r₀).hom
        (chartBasePoint D C preservation composition unitCoherence associativity comparison symmetry stability square universality compatibility h dualityNaturality polarizationStability htor q V U c r₀).finiteFibers htor
        (component (chartT V U) c).property.torsionUnits X₀).obj ((hodgeLevelFunctor D C).obj V.obj))
    (hx : PositiveObjectCondition D C hΦ preservation composition unitCoherence associativity comparison symmetry stability square universality
      (D.harrisTaylorReflexStructure C (component (chartT V U) c).obj.hom) X₀)
    (hn : HarrisNumericalWeilLevel.NumericalObjectCondition D C preservation composition unitCoherence associativity comparison symmetry stability square universality L (component (chartT V U) c).obj.hom X₀)
    (hZ : (chartCls' V (chartT V U) (chartG V U) c).val (chartBasePoint D C preservation composition unitCoherence associativity comparison symmetry stability square universality compatibility h dualityNaturality polarizationStability htor q V U c r₀) =
      HarrisNumericalWeilLevel.classOf D C hΦ preservation composition unitCoherence associativity comparison symmetry stability square universality
        (D.harrisTaylorReflexStructure C (component (chartT V U) c).obj.hom)
        compatibility h _ _ htor (component (chartT V U) c).property.torsionUnits
        (component (chartT V U) c).property.pairAdditivity L (component (chartT V U) c).obj.hom ⟨X₀, o⟩ hx hn)
    (ξ₀ : letI := auxiliaryStarRing D C
      Tate.WeilAdelicFrame preservation composition unitCoherence associativity comparison
        symmetry stability X₀.hasDual X₀.geometry X₀.inversePoincare X₀.evaluation
        compatibility X₀.polarization h X₀.actionObj.action A (D.harrisHodgePELForm C)
        (chartBasePoint D C preservation composition unitCoherence associativity comparison symmetry stability square universality compatibility h dualityNaturality polarizationStability htor q V U c r₀).hom)
    (hξ : o.1 = Quotient.mk _ ξ₀)
    (N : letI := auxiliaryStarRing D C
      ComplexPeriodNeighborhood (S := SC V U c) X₀.actionObj.abelianScheme u r₀)
    {d : ℕ} [IsAffine (SC V U c).left] (hS : SmoothOfRelativeDimension d (SC V U c).hom)
    (ηB : letI := auxiliaryStarRing D C
        letI := Shimura.PEL.scalarExtensionAlgebraModule A A (Global.FiniteAdeles ℚ)
        Tate.AdelicFrame (complexAbelianFiber (S := SC V U c) X₀.actionObj.abelianScheme
          (⟨r₀, N.mem⟩ : N.neighborhood).val) h
          (N.fiberAction X₀.actionObj.action ⟨r₀, N.mem⟩) (Global.FiniteAdeles ℚ ⊗[ℚ] A)
          (𝟙 ComplexBase))
    (hB : letI := auxiliaryStarRing D C
      ∀ z, ηB z = (chartFamilyFrame D C preservation composition unitCoherence associativity comparison symmetry stability square universality compatibility h dualityNaturality polarizationStability htor q V U c r₀ X₀ o ξ₀ r₀ (Iso.refl (fiberFunctor (chartBasePoint D C preservation composition unitCoherence associativity comparison symmetry stability square universality compatibility h dualityNaturality polarizationStability htor q V U c r₀).hom (chartBasePoint D C preservation composition unitCoherence associativity comparison symmetry stability square universality compatibility h dualityNaturality polarizationStability htor q V U c r₀).finiteFibers))).1 z)
    (qq : N.neighborhood) (γ : Path ⟨r₀, N.mem⟩ (chartNeighborhoodLift D C preservation composition unitCoherence associativity comparison symmetry stability square universality compatibility h u dualityNaturality polarizationStability htor q V U c r₀ X₀ N qq)) :
    letI := auxiliaryStarRing D C
    letI : TopologicalSpace (HarrisRegularFormClasses D) := ⊥
    ∃ (Y : PositivePolarizedAction D C preservation composition unitCoherence associativity comparison symmetry stability square universality (S := ComplexBase)) (ηY : ComplexWeilFrame D C preservation composition unitCoherence associativity comparison symmetry stability square universality compatibility h Y)
      (hY : PositiveObjectCondition D C hΦ preservation composition unitCoherence associativity comparison symmetry stability square universality (D.harrisTaylorReflexStructure C β) Y)
      (_ : Y.actionObj.abelianScheme =
        complexAbelianFiber X₀.actionObj.abelianScheme (chartNeighborhoodLift D C preservation composition unitCoherence associativity comparison symmetry stability square universality compatibility h u dualityNaturality polarizationStability htor q V U c r₀ X₀ N qq).val),
      HEq Y.actionObj.action (N.fiberAction X₀.actionObj.action (chartNeighborhoodLift D C preservation composition unitCoherence associativity comparison symmetry stability square universality compatibility h u dualityNaturality polarizationStability htor q V U c r₀ X₀ N qq)) ∧
      (∀ (tu : ∀ n : Index (fun _ : ℕ => True), IsUnit (n.val : Γ((SC V U c).left, ⊤)))
        (hq : ∀ Z : Cover (SC V U c).left, Finite (Fiber r₀.left Z))
        (hr : ∀ Z : Cover (SC V U c).left, Finite (Fiber (chartNeighborhoodLift D C preservation composition unitCoherence associativity comparison symmetry stability square universality compatibility h u dualityNaturality polarizationStability htor q V U c r₀ X₀ N qq).val.left Z))
        (hq' : ∀ Z : Cover (SC V U c).left, Finite (Fiber (𝟙 _ ≫ r₀.left) Z))
        (hr' : ∀ Z : Cover (SC V U c).left, Finite (Fiber (𝟙 _ ≫ (chartNeighborhoodLift D C preservation composition unitCoherence associativity comparison symmetry stability square universality compatibility h u dualityNaturality polarizationStability htor q V U c r₀ X₀ N qq).val.left) Z))
        (z : Global.FiniteAdeles ℚ ⊗[ℚ] A),
        HEq (ηY.1 z) (N.rationalTateTransport htor tu hS γ hq hr hq' hr' (ηB z))) ∧
      cmHarrisPeriodClassEquiv D C preservation composition unitCoherence associativity comparison symmetry stability square universality compatibility h u hpol hreal hR harith htor V
          (pointedEquiv V (chartComplexPoint D C preservation composition unitCoherence associativity comparison symmetry stability square universality compatibility h dualityNaturality polarizationStability htor q V U c qq.val)) =
        HarrisRegularPeriod.periodLevelEquiv D C harith hreal
          (CompactOpenLevel.inverseOpposite V.obj)
          (framePeriodClass D C preservation composition unitCoherence associativity comparison symmetry stability square universality compatibility h u hpol hreal
            (CompactOpenLevel.inverseOpposite V.obj).subgroup Y hY ηY) := by
  let := auxiliaryStarRing D C
  obtain ⟨hY, hPhi⟩ := chart_period_family D C preservation composition unitCoherence associativity comparison symmetry stability square universality compatibility h u hpol hreal hR harith dualityNaturality polarizationStability htor q V U c r₀ X₀ o hx hn
    hZ ξ₀ hξ qq.val (chartPath D C preservation composition unitCoherence associativity comparison symmetry stability square universality compatibility h u dualityNaturality polarizationStability htor q V U c r₀ X₀ N hS (chartNeighborhoodLift D C preservation composition unitCoherence associativity comparison symmetry stability square universality compatibility h u dualityNaturality polarizationStability htor q V U c r₀ X₀ N qq) γ)
  refine ⟨_, _, hY, rfl, HEq.rfl, fun tu hq hr hq' hr' z => ?_, hPhi⟩
  rw [hB z]
  exact heq_of_eq <| chartFamilyFrame_transport_path D C preservation composition unitCoherence associativity comparison symmetry stability square universality compatibility h u dualityNaturality polarizationStability htor q V U c r₀ X₀ o ξ₀ N hS (chartNeighborhoodLift D C preservation composition unitCoherence associativity comparison symmetry stability square universality compatibility h u dualityNaturality polarizationStability htor q V U c r₀ X₀ N qq) γ z

set_option maxRecDepth 4000 in
include u hpol hreal hR harith in
/-- **Local continuity of the period comparison.** On a period neighborhood of
a complex point of the component of a connected affine chart, the period
comparison of the attached complex points is continuous. At every point of the
neighborhood the class is the period class of the pulled-back datum along a
path from the base point, whose Weil frame is the Tate transport of the base
frame. The variation lemma, with the constant sign of the normalized forms,
presents all these classes by regular periods with the finite frame of a fixed
period, twist forms positive rational multiples of its twist form, and the
conjugated transported complex structures, which vary continuously. -/
theorem chart_period_continuous (V : SmallCMLevel D) (U : (XC V).left.Opens)
    [IsLocallyNoetherian U] [ConnectedSpace U] (c : _root_.ConnectedComponents U)
    (r₀ : RationalPoint ℂ (SC V U c))
    (X₀ : PositivePolarizedAction D C preservation composition unitCoherence associativity comparison symmetry stability square universality (S := (component (chartT V U) c).obj.left))
    (o : letI := auxiliaryStarRing D C
      (PolarizedWeilLevel.levelTower preservation composition unitCoherence associativity
        comparison symmetry stability square universality compatibility h A
        (D.harrisHodgePELForm C) (chartBasePoint D C preservation composition unitCoherence associativity comparison symmetry stability square universality compatibility h dualityNaturality polarizationStability htor q V U c r₀).hom
        (chartBasePoint D C preservation composition unitCoherence associativity comparison symmetry stability square universality compatibility h dualityNaturality polarizationStability htor q V U c r₀).finiteFibers htor
        (component (chartT V U) c).property.torsionUnits X₀).obj ((hodgeLevelFunctor D C).obj V.obj))
    (hx : PositiveObjectCondition D C hΦ preservation composition unitCoherence associativity comparison symmetry stability square universality
      (D.harrisTaylorReflexStructure C (component (chartT V U) c).obj.hom) X₀)
    (hn : HarrisNumericalWeilLevel.NumericalObjectCondition D C preservation composition unitCoherence associativity comparison symmetry stability square universality L (component (chartT V U) c).obj.hom X₀)
    (hZ : (chartCls' V (chartT V U) (chartG V U) c).val (chartBasePoint D C preservation composition unitCoherence associativity comparison symmetry stability square universality compatibility h dualityNaturality polarizationStability htor q V U c r₀) =
      HarrisNumericalWeilLevel.classOf D C hΦ preservation composition unitCoherence associativity comparison symmetry stability square universality
        (D.harrisTaylorReflexStructure C (component (chartT V U) c).obj.hom)
        compatibility h _ _ htor (component (chartT V U) c).property.torsionUnits
        (component (chartT V U) c).property.pairAdditivity L (component (chartT V U) c).obj.hom ⟨X₀, o⟩ hx hn)
    (ξ₀ : letI := auxiliaryStarRing D C
      Tate.WeilAdelicFrame preservation composition unitCoherence associativity comparison
        symmetry stability X₀.hasDual X₀.geometry X₀.inversePoincare X₀.evaluation
        compatibility X₀.polarization h X₀.actionObj.action A (D.harrisHodgePELForm C)
        (chartBasePoint D C preservation composition unitCoherence associativity comparison symmetry stability square universality compatibility h dualityNaturality polarizationStability htor q V U c r₀).hom)
    (hξ : o.1 = Quotient.mk _ ξ₀)
    (N : letI := auxiliaryStarRing D C
      ComplexPeriodNeighborhood (S := SC V U c) X₀.actionObj.abelianScheme u r₀)
    {d : ℕ} [IsAffine (SC V U c).left] (hS : SmoothOfRelativeDimension d (SC V U c).hom) :
    letI : TopologicalSpace (HarrisRegularFormClasses D) := ⊥
    Continuous (fun qq : N.neighborhood =>
      cmHarrisPeriodClassEquiv D C preservation composition unitCoherence associativity comparison symmetry stability square universality compatibility h u hpol hreal hR harith htor V
        (pointedEquiv V (chartComplexPoint D C preservation composition unitCoherence associativity comparison symmetry stability square universality compatibility h dualityNaturality polarizationStability htor q V U c qq.val))) := by
  let := auxiliaryStarRing D C
  let _ : TopologicalSpace (HarrisRegularFormClasses D) := ⊥
  have : IsSimpleRing A := D.simple
  have : PathConnectedSpace N.neighborhood := N.pathConnectedSpace
  obtain ⟨γf, -⟩ : ∃ γf : ∀ qq : N.neighborhood, Path ⟨r₀, N.mem⟩ qq, True :=
    ⟨fun qq => PathConnectedSpace.somePath _ qq, trivial⟩
  obtain ⟨tu, -⟩ : ∃ tu : ∀ n : Index (fun _ : ℕ => True),
      IsUnit (n.val : Γ((SC V U c).left, ⊤)), True :=
    ⟨(component (chartT V U) c).property.torsionUnits, trivial⟩
  obtain ⟨hfib, -⟩ : ∃ hfib : ∀ p : N.neighborhood, ∀ Z : Cover (SC V U c).left,
      Finite (Fiber p.val.left Z), True :=
    ⟨fun p => (HarrisGeometricPoint.mk ℂ p.val.left).finiteFibers, trivial⟩
  obtain ⟨hfib', -⟩ : ∃ hfib' : ∀ p : N.neighborhood, ∀ Z : Cover (SC V U c).left,
      Finite (Fiber (𝟙 _ ≫ p.val.left) Z), True :=
    ⟨fun p => (HarrisGeometricPoint.mk ℂ (𝟙 _ ≫ p.val.left)).finiteFibers, trivial⟩
  obtain ⟨X, ηX, hX, eX, ηB, hXi, hηX, hB⟩ := chart_base_data D C preservation composition unitCoherence associativity comparison symmetry stability square universality compatibility h u dualityNaturality polarizationStability htor q V U c r₀ X₀ o hx ξ₀ N
  obtain ⟨fN, ΩX, x, hΩX, hxper⟩ := exists_weilFramePeriod_transport D C preservation composition unitCoherence associativity comparison symmetry stability square universality compatibility h u hpol hreal X hX ηX N
    X₀.actionObj.action ⟨r₀, N.mem⟩ eX hXi ηB hηX
  have hpt := fun qq : N.neighborhood => chart_point_data D C preservation composition unitCoherence associativity comparison symmetry stability square universality compatibility h u hpol hreal hR harith dualityNaturality polarizationStability htor q V U c r₀ X₀ o hx hn hZ ξ₀ hξ N hS ηB hB qq (γf _)
  choose Y ηY hY eY hYi hYT hPhi using hpt
  have hlift := chartNeighborhoodLift_eq D C preservation composition unitCoherence associativity comparison symmetry stability square universality compatibility h u dualityNaturality polarizationStability htor q V U c r₀ X₀ N
  have hratL := fun qq : N.neighborhood => exists_rat_normalizedForm_transport D C preservation composition unitCoherence associativity comparison symmetry stability square universality compatibility h u hpol htor
    X (Y qq) ηX (ηY qq) N tu hS X₀.actionObj.action (γf (chartNeighborhoodLift D C preservation composition unitCoherence associativity comparison symmetry stability square universality compatibility h u dualityNaturality polarizationStability htor q V U c r₀ X₀ N qq))
    (hfib _) (hfib _) (hfib' _) (hfib' _) eX (eY qq) hXi (hYi qq) fN ΩX hΩX ηB hηX
    (hYT qq tu _ _ _ _)
  have hrat : ∀ p : N.neighborhood, ∃ (Ω : _) (r : ℚ), ∀ a a' : A,
      u.normalizedRegularForm (N.fiberAction X₀.actionObj.action p)
          (N.transportedFrame X₀.actionObj.action ⟨r₀, N.mem⟩ p fN) Ω a a' =
        r * u.normalizedRegularForm (N.fiberAction X₀.actionObj.action ⟨r₀, N.mem⟩) fN ΩX a a' := by
    intro p
    rw [← hlift p]
    exact hratL p
  have hsign := N.normalizedForm_transported_pos X₀.actionObj.action ⟨r₀, N.mem⟩ fN ΩX hrat
  have hvar := fun qq : N.neighborhood => framePeriodClass_variation_transport D C preservation composition unitCoherence associativity comparison symmetry stability square universality compatibility h u hpol hreal htor
    (CompactOpenLevel.inverseOpposite V.obj).subgroup X (Y qq) (hY qq) ηX (ηY qq) N tu hS
    X₀.actionObj.action (γf (chartNeighborhoodLift D C preservation composition unitCoherence associativity comparison symmetry stability square universality compatibility h u dualityNaturality polarizationStability htor q V U c r₀ X₀ N qq))
    (hfib _) (hfib _) (hfib' _) (hfib' _) eX (eY qq) hXi (hYi qq) fN ΩX hΩX ηB hηX
    (hYT qq tu _ _ _ _) x hxper (hsign _)
  choose y hy using hvar
  choose r hr htw using fun qq => (hy qq).2.2.2
  have hliftc : Continuous fun qq : N.neighborhood => chartNeighborhoodLift D C preservation composition unitCoherence associativity comparison symmetry stability square universality compatibility h u dualityNaturality polarizationStability htor q V U c r₀ X₀ N qq :=
    continuous_id.congr fun qq => (hlift qq).symm
  have hF := (N.continuous_realRegularPeriodHom_transportedFrame X₀.actionObj.action
    ⟨r₀, N.mem⟩ fN).comp hliftc
  have hcont : Continuous fun qq => N.realFrameCoordinates X₀.actionObj.action ⟨r₀, N.mem⟩ fN
      ((y qq).hodge.hom Complex.I) := by
    refine hF.neg.congr fun qq => ?_
    rw [(hy qq).2.2.1, Langlands.Shimura.RegularHodge.conjugateHom_I, map_neg]
    rfl
  refine (continuous_periodLevelEquiv_of_twist D C harith hreal
    (CompactOpenLevel.inverseOpposite V.obj) x y r hr (fun qq => (hy qq).2.1) htw
    (N.realFrameCoordinates X₀.actionObj.action ⟨r₀, N.mem⟩ fN) hcont).congr fun qq => ?_
  rw [hPhi qq, (hy qq).1]


end Local

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
