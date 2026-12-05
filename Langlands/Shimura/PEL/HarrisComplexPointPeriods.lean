import Langlands.Shimura.PEL.HarrisComplexPeriodComparison
import Langlands.Shimura.PEL.HarrisComplexPointClasses

/-! # Period classes of complex points through a chart -/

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

/-- **Period of a complex point through a chart.** For a complex point
factoring through a chart arrow `k` and the map `g`, if the class of `g` on
the image component is represented at a geometric point `a₀` by a datum
whose orbit is that of the Weil frame `ξ₀`, then the period comparison of
the point is the level coordinate of the period class of the pulled-back
object, with the base change of the transport of `ξ₀` along `α`. -/
theorem cmHarrisPeriodClassEquiv_chart (V : SmallCMLevel D) (T : DisBases)
    (g : T ⟶ (chosen V).base) (k : complexTest ⟶ T)
    (c : _root_.ConnectedComponents T.obj.left)
    (hc : componentMap k.hom.left fieldTestComponent = c) (p : points V)
    (hp : letI : Algebra F ℂ :=
        ((cmHarrisComplexEmbedding D C).comp (algebraMap F (AlgebraicClosure F))).toAlgebra
      (overHomeomorph V p : (complexTest).obj ⟶ ((overTower).obj V)) = k.hom ≫ g.hom)
    (a₀ : HarrisGeometricPoint (component T c).obj.left)
    (X₀ : PositivePolarizedAction D C preservation composition unitCoherence associativity
      comparison symmetry stability square universality (S := (component T c).obj.left))
    (o : letI := auxiliaryStarRing D C
      (PolarizedWeilLevel.levelTower preservation composition unitCoherence associativity
        comparison symmetry stability square universality compatibility h A
        (D.harrisHodgePELForm C) a₀.hom a₀.finiteFibers htor
        (component T c).property.torsionUnits X₀).obj ((hodgeLevelFunctor D C).obj V.obj))
    (hx : PositiveObjectCondition D C hΦ preservation composition unitCoherence
      associativity comparison symmetry stability square universality
      (D.harrisTaylorReflexStructure C (component T c).obj.hom) X₀)
    (hn : HarrisNumericalWeilLevel.NumericalObjectCondition D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality L
      (component T c).obj.hom X₀)
    (hZ : (chartCls V T g c).val a₀ =
      HarrisNumericalWeilLevel.classOf D C hΦ preservation composition unitCoherence
        associativity comparison symmetry stability square universality
        (D.harrisTaylorReflexStructure C (component T c).obj.hom)
        compatibility h a₀.hom a₀.finiteFibers htor (component T c).property.torsionUnits
        (component T c).property.pairAdditivity L (component T c).obj.hom ⟨X₀, o⟩ hx hn)
    (α : fiberFunctor a₀.hom a₀.finiteFibers ≅
      fiberFunctor ((HarrisGeometricPoint.identity ℂ).comp (chartPt T k c hc)).hom
        ((HarrisGeometricPoint.identity ℂ).comp (chartPt T k c hc)).finiteFibers)
    (ξ₀ : letI := auxiliaryStarRing D C
      Tate.WeilAdelicFrame preservation composition unitCoherence associativity comparison
        symmetry stability X₀.hasDual X₀.geometry X₀.inversePoincare X₀.evaluation
        compatibility X₀.polarization h X₀.actionObj.action A (D.harrisHodgePELForm C)
        a₀.hom)
    (hξ : o.1 = Quotient.mk _ ξ₀) :
    letI := auxiliaryStarRing D C
    letI : ∀ k : Index (fun _ => True),
        IsFinite (mu (Spec (CommRingCat.of ℂ)) k.val).X.hom := (connected).property.muFinite
    letI : ∀ k : Index (fun _ => True),
        Etale (mu (Spec (CommRingCat.of ℂ)) k.val).X.hom := (connected).property.muEtale
    ∃ (hY : PositiveObjectCondition D C hΦ preservation composition unitCoherence
        associativity comparison symmetry stability square universality
        (D.harrisTaylorReflexStructure C β)
        (levelDataBaseChange D C preservation composition unitCoherence associativity
          comparison symmetry stability square universality dualityNaturality
          polarizationStability (chartPt T k c hc) compatibility h
          (HarrisGeometricPoint.identity ℂ).hom (HarrisGeometricPoint.identity ℂ).finiteFibers
          ((HarrisGeometricPoint.identity ℂ).comp (chartPt T k c hc)).finiteFibers htor
          (component T c).property.torsionUnits (connected).property.torsionUnits
          (unpointedPullbackDualData D C preservation composition unitCoherence associativity
            comparison symmetry stability square universality (chartArrow T k c hc))
          V.obj
          (HarrisTaylorLieWeilLevel.pointMapRepresentative D C preservation composition
            unitCoherence associativity comparison symmetry stability square universality
            compatibility h htor (component T c).property.torsionUnits α V.obj ⟨X₀, o⟩)).1),
      cmHarrisPeriodClassEquiv D C preservation composition unitCoherence associativity
          comparison symmetry stability square universality compatibility h u hpol hreal hR
          harith htor V (pointedEquiv V p) =
        HarrisRegularPeriod.periodLevelEquiv D C harith hreal
          (CompactOpenLevel.inverseOpposite V.obj)
          (framePeriodClass D C preservation composition unitCoherence associativity
            comparison symmetry stability square universality compatibility h u hpol hreal
            (CompactOpenLevel.inverseOpposite V.obj).subgroup _ hY
            ((Tate.weilAdelicFrameBaseChange (chartPt T k c hc) X₀.actionObj.abelianScheme
              preservation composition unitCoherence associativity comparison symmetry
              stability universality X₀.hasDual X₀.geometry X₀.inversePoincare
              X₀.evaluation _ _ _ _ compatibility X₀.polarization h X₀.actionObj.action
              A (D.harrisHodgePELForm C) (HarrisGeometricPoint.identity ℂ).hom).symm
              (Tate.weilAdelicFrameTransport preservation composition unitCoherence
                associativity comparison symmetry stability compatibility
                rationalWeilGeometricTransport X₀.hasDual X₀.geometry X₀.inversePoincare
                X₀.evaluation X₀.polarization h X₀.actionObj.action A
                (D.harrisHodgePELForm C) htor (component T c).property.torsionUnits α ξ₀))) := by
  let := auxiliaryStarRing D C
  let : ∀ k : Index (fun _ => True), IsFinite (mu (Spec (CommRingCat.of ℂ)) k.val).X.hom :=
    (connected).property.muFinite
  let : ∀ k : Index (fun _ => True), Etale (mu (Spec (CommRingCat.of ℂ)) k.val).X.hom :=
    (connected).property.muEtale
  obtain ⟨hx', hn', heq⟩ := cmHarrisComplexPointedClassEquiv_eq_classOf D C preservation
    composition unitCoherence associativity comparison symmetry stability square universality
    dualityNaturality polarizationStability compatibility h htor q (cmHarrisComplexEmbedding D C)
    V T g k c hc p hp a₀ ⟨X₀, o⟩ hx hn hZ α
  refine ⟨hx', ?_⟩
  rw [heq]
  rcases o with ⟨o, ho⟩
  obtain rfl : o = Quotient.mk _ ξ₀ := hξ
  exact congrArg (HarrisRegularPeriod.periodLevelEquiv D C harith hreal
      (CompactOpenLevel.inverseOpposite V.obj))
    ((numericalPeriodClass_classOf D C preservation composition unitCoherence associativity
      comparison symmetry stability square universality compatibility h u hpol hreal
      (HarrisGeometricPoint.identity ℂ).finiteFibers htor (connected).property.torsionUnits
      (connected).property.pairAdditivity _ hx' hn').trans
      (dataPeriodClass_eq D C preservation composition unitCoherence associativity comparison
        symmetry stability square universality compatibility h u hpol hreal
        (HarrisGeometricPoint.identity ℂ).finiteFibers htor (connected).property.torsionUnits
        _ hx' _ rfl))

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
