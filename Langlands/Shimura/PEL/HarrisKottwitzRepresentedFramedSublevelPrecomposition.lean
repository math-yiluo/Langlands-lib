import Langlands.Shimura.PEL.HarrisKottwitzFramedSublevelLiftComposition
import Langlands.Shimura.PEL.HarrisKottwitzFramedSublevelPointTransport
import Langlands.Shimura.PEL.HarrisKottwitzRepresentedFramedSublevel

/-! # Precomposition of represented framed Harris sublevel lifts -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option quotPrecheck false
set_option hygiene false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField _root_.Algebra Langlands.AbelianScheme HarrisPolarizedWeilLevel
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open Langlands.AlgebraicGeometry.FiniteEtale Langlands.GroupScheme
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

local notation "Bases" => AdmissibleCMBaseCategory D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
local notation "componentwise" => ComponentwiseAdmissibleCMBase D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
local notation "DisBases" => ComponentwiseAdmissibleCMBaseCategory D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
local notation "duals" => unpointedPullbackDualData D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
local notation "asDis" X:max hX:max => (⟨(X).obj, hX⟩ : DisBases)
local notation "hΦ" => isCMSection_harrisCMSection E (algebraMap L F) τ₀
local notation "levelSubgroup" U => ((hodgeLevelFunctor D C).obj U).toSubgroup
local notation "rightAt" P:max s:max => Tate.weilAdelicFrameRightAction preservation composition
  unitCoherence associativity comparison symmetry stability (P).hasDual (P).geometry
  (P).inversePoincare (P).evaluation compatibility (P).polarization h (P).actionObj.action A
  (D.harrisHodgePELForm C) s
local notation "FrameAt" P:max s:max => Tate.WeilAdelicFrame preservation composition
  unitCoherence associativity comparison symmetry stability (P).hasDual (P).geometry
  (P).inversePoincare (P).evaluation compatibility (P).polarization h (P).actionObj.action A
  (D.harrisHodgePELForm C) s
local notation "monAt" P:max X:max t:max => Tate.weilAdelicFrameMonodromyAction preservation
  composition unitCoherence associativity comparison symmetry stability compatibility
  rationalWeilGeometricTransport (P).hasDual (P).geometry (P).inversePoincare (P).evaluation
  (P).polarization h (P).actionObj.action A (D.harrisHodgePELForm C)
  (t).hom (t).finiteFibers htor (X).property.torsionUnits
local notation "commAt" P:max X:max t:max => Tate.weilAdelicFrameActionsComm preservation
  composition unitCoherence associativity comparison symmetry stability compatibility
  rationalWeilGeometricTransport (P).hasDual (P).geometry (P).inversePoincare (P).evaluation
  (P).polarization h (P).actionObj.action A (D.harrisHodgePELForm C)
  (t).hom (t).finiteFibers htor (X).property.torsionUnits
local notation "DataAt" X:max t:max => HarrisLevelData D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality compatibility h
  (t).hom (t).finiteFibers htor (X).property.torsionUnits
local notation "Good" X:max => PositiveObjectCondition D C hΦ preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  (D.harrisTaylorReflexStructure C (X).obj.hom)
local notation "Numerical" X:max => HarrisNumericalWeilLevel.NumericalObjectCondition D C
  preservation composition unitCoherence associativity comparison symmetry stability square
  universality L (X).obj.hom
local notation "classAt" X:max t:max => HarrisNumericalWeilLevel.classOf D C hΦ preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  (D.harrisTaylorReflexStructure C (X).obj.hom) compatibility h (t).hom (t).finiteFibers htor
  (X).property.torsionUnits (X).property.pairAdditivity L (X).obj.hom

variable (R : ∀ U : SmallCMLevel D,
  CMLevelRepresentation D C preservation composition unitCoherence associativity
    comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor U)

local notation "pointedEquiv" => representedCMPointedHomEquiv D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor R

local notation "evaluate" X:max => unpointedClassTowerEvaluationIso D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality compatibility h htor X
local notation "moveClass" X:max => classPointMap D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality (X).obj.hom
  compatibility h htor (X).property.torsionUnits (X).property.pairAdditivity
local notation "moveRep" X:max => HarrisTaylorLieWeilLevel.pointMapRepresentative D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  compatibility h htor (X).property.torsionUnits
local notation "representedLift" => representedCMFramedSublevelMap D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor R

/-- The pointed evaluation of a represented morphism at a second point is the
class transported from the first point along any finite étale path. -/
theorem representedCMPointedHomEquiv_transport (V : SmallCMLevel D) {T : Bases}
    (hT : componentwise T.obj) (s t : HarrisGeometricPoint T.obj.left)
    (path : fiberFunctor s.hom s.finiteFibers ≅ fiberFunctor t.hom t.finiteFibers)
    (g : asDis T hT ⟶ (R V).base) :
    pointedEquiv V hT t g = (moveClass T) path V.obj (pointedEquiv V hT s g) := by
  let cls := representedCMConnectedClass D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor R V hT g
  let cmp := geometricClassComparison D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality T.obj.hom compatibility h htor
    T.property.torsionUnits T.property.pairAdditivity s t
  have hcmp : ((evaluate T) s ≪≫ cmp).hom = ((evaluate T) t).hom :=
    congrArg Iso.hom (geometricFamilyEvaluationIso_comparison D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality T.obj.hom
      compatibility h htor T.property.torsionUnits T.property.pairAdditivity s t)
  have hap := ConcreteCategory.congr_hom (NatTrans.congr_app hcmp V.obj) cls
  change (cmp.hom.app V.obj) (pointedEquiv V hT s g) = pointedEquiv V hT t g at hap
  change (classGeometricPointTowerIso D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality T.obj.hom compatibility h
    htor T.property.torsionUnits T.property.pairAdditivity s.hom t.hom s.finiteFibers
    t.finiteFibers).hom.app V.obj (pointedEquiv V hT s g) = _ at hap
  rw [classGeometricPointTowerIso_eq_path D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality T.obj.hom compatibility h
    htor T.property.torsionUnits T.property.pairAdditivity path] at hap
  exact hap.symm

variable {S T Z : Bases} (b : T ⟶ S) (c : Z ⟶ T)
  (s : HarrisGeometricPoint T.obj.left) (a : HarrisGeometricPoint Z.obj.left)

local notation "t" => a.comp c.hom.left
local notation "sb" => s.comp b.hom.left
local notation "tb" => (t).comp b.hom.left
local notation "ab" => a.comp (c ≫ b).hom.left
local notation "framePoint" P:max => Tate.weilAdelicFramePointEq preservation composition
  unitCoherence associativity comparison symmetry stability (P).hasDual (P).geometry
  (P).inversePoincare (P).evaluation compatibility (P).polarization h (P).actionObj.action A
  (D.harrisHodgePELForm C) (Category.assoc a.hom c.hom.left b.hom.left)
local notation "transFrame" P:max => Tate.weilAdelicFrameTransport preservation composition
  unitCoherence associativity comparison symmetry stability compatibility rationalWeilGeometricTransport
  (P).hasDual (P).geometry (P).inversePoincare (P).evaluation (P).polarization h
  (P).actionObj.action A (D.harrisHodgePELForm C) htor S.property.torsionUnits
local notation "sublevel" => framedSublevelPointLift D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor b.hom.left s.hom (sb).finiteFibers s.finiteFibers
  S.property.torsionUnits T.property.torsionUnits (duals b)
local notation "sublevelAtT" => framedSublevelPointLift D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor b.hom.left (t).hom (tb).finiteFibers (t).finiteFibers
  S.property.torsionUnits T.property.torsionUnits (duals b)
local notation "directFine" => directFramedSublevelPointLift D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability b.hom.left c.hom.left compatibility h a.hom a.finiteFibers (tb).finiteFibers
  (ab).finiteFibers htor S.property.torsionUnits Z.property.torsionUnits (duals (c ≫ b))
/-- Represent the direct finer lift along a composite at its final base. -/
def representedCMDirectFramedSublevelMap {U V : SmallCMLevel D} (hZ : componentwise Z.obj)
    (x : (DataAt S (tb)) U.obj) :
    letI := auxiliaryStarRing D C
    letI := rightAt x.1 ((ab).hom)
    letI := monAt x.1 S (ab)
    letI := commAt x.1 S (ab)
    ∀ (eta : FrameAt x.1 ((tb).hom)),
      let etaD : FrameAt x.1 ((ab).hom) := (framePoint x.1) eta
      ∀ (hfix : ∀ σ : FundamentalGroup a.hom a.finiteFibers,
        fundamentalGroupMap (c ≫ b).hom.left a.hom (ab).hom rfl a.finiteFibers (ab).finiteFibers σ •
          RightOrbit.mk (levelSubgroup V.obj) etaD = RightOrbit.mk (levelSubgroup V.obj) etaD),
      let y : (DataAt Z a) V.obj := directFine U.obj V.obj x eta hfix
      (Good Z) y.1 → (Numerical Z) y.1 → (asDis Z hZ ⟶ (R V).base) := by
  intro eta etaD hfix y hy hny
  exact representedLift a V hZ y hy hny

set_option maxHeartbeats 3200000 in
/-- Precomposition of the represented lift is the direct lift of the transported
frame. The fine orbits are fixed at both intermediate points and on the final base. -/
theorem representedCMFramedSublevelMap_precomp {U V : SmallCMLevel D}
    (hT : componentwise T.obj) (hZ : componentwise Z.obj)
    (path : fiberFunctor s.hom s.finiteFibers ≅ fiberFunctor (t).hom (t).finiteFibers)
    (x : (DataAt S (sb)) U.obj) :
    letI := auxiliaryStarRing D C
    letI := rightAt x.1 ((sb).hom)
    letI := monAt x.1 S (sb)
    letI := commAt x.1 S (sb)
    letI := rightAt x.1 ((tb).hom)
    letI := monAt x.1 S (tb)
    letI := commAt x.1 S (tb)
    letI := rightAt x.1 ((ab).hom)
    letI := monAt x.1 S (ab)
    letI := commAt x.1 S (ab)
    ∀ (eta : FrameAt x.1 ((sb).hom))
      (hfixS : ∀ σ : FundamentalGroup s.hom s.finiteFibers,
        fundamentalGroupMap b.hom.left s.hom (sb).hom rfl s.finiteFibers (sb).finiteFibers σ •
          RightOrbit.mk (levelSubgroup V.obj) eta = RightOrbit.mk (levelSubgroup V.obj) eta),
      let pb := pathPushforward b.hom.left (sb).finiteFibers (tb).finiteFibers path
      let x' := (moveRep S) pb U.obj x
      let eta' : FrameAt x.1 ((tb).hom) := (transFrame x.1) pb eta
      let etaD : FrameAt x.1 ((ab).hom) := (framePoint x.1) eta'
      ∀ (_ : ∀ σ : FundamentalGroup (t).hom (t).finiteFibers,
        fundamentalGroupMap b.hom.left (t).hom (tb).hom rfl (t).finiteFibers (tb).finiteFibers σ •
          RightOrbit.mk (levelSubgroup V.obj) eta' = RightOrbit.mk (levelSubgroup V.obj) eta')
      (hfixD : ∀ σ : FundamentalGroup a.hom a.finiteFibers,
        fundamentalGroupMap (c ≫ b).hom.left a.hom (ab).hom rfl a.finiteFibers (ab).finiteFibers σ •
          RightOrbit.mk (levelSubgroup V.obj) etaD = RightOrbit.mk (levelSubgroup V.obj) etaD),
      let y := sublevel x eta hfixS
      let w := directFine U.obj V.obj x' eta' hfixD
      ∀ (hy : (Good T) y.1) (hny : (Numerical T) y.1)
        (hw : (Good Z) w.1) (hnw : (Numerical Z) w.1),
        (ObjectProperty.homMk c.hom : asDis Z hZ ⟶ asDis T hT) ≫ representedLift s V hT y hy hny =
          representedCMDirectFramedSublevelMap D C preservation composition unitCoherence
            associativity comparison symmetry stability square universality dualityNaturality
            polarizationStability compatibility h htor R b c a hZ x' eta' hfixD hw hnw := by
  let := auxiliaryStarRing D C
  intro eta hfixS pb x' eta' etaD hfixT hfixD y w hy hny hw hnw
  let y' := sublevelAtT x' eta' hfixT
  have hy' : (Good T) y'.1 := hy
  have hny' : (Numerical T) y'.1 := hny
  let k := representedLift s V hT y hy hny
  have hk : pointedEquiv V hT s k = (classAt T s) y hy hny := Equiv.apply_symm_apply _ _
  have hrep := framedSublevelPointLift_transport D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor b.hom.left (sb).finiteFibers (tb).finiteFibers
    S.property.torsionUnits T.property.torsionUnits (duals b) path x eta hfixS hfixT
  have hk' : pointedEquiv V hT (t) k = (classAt T (t)) y' hy' hny' := by
    rw [representedCMPointedHomEquiv_transport D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor R V hT s (t) path, hk, classPointMap_classOf]
    exact numericalClassOf_congr D C preservation composition unitCoherence associativity
      comparison symmetry stability square universality compatibility h htor T.obj.hom (t).hom
      (t).finiteFibers T.property.torsionUnits T.property.pairAdditivity hrep hy hy' hny hny'
  apply (pointedEquiv V hZ a).injective
  change pointedEquiv V hZ a ((ObjectProperty.homMk c.hom : asDis Z hZ ⟶ asDis T hT) ≫ k) =
    pointedEquiv V hZ a (representedLift a V hZ w hw hnw)
  rw [representedCMPointedHomEquiv_comp, hk']
  obtain ⟨hz, hnz, hpull⟩ := geometricFamilyPointPullback_classOf D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor c.hom.left T.obj.hom Z.obj.hom (Over.w c.hom)
    T.property.lieNaturality T.property.torsionUnits Z.property.torsionUnits (duals c)
    T.property.pairAdditivity Z.property.pairAdditivity a y' hy' hny'
  rw [hpull]
  trans (classAt Z a) w hw hnw
  · apply Subtype.ext
    apply Subtype.ext
    symm
    apply Quotient.sound
    exact framedSublevelPointLift_comp_related D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability b.hom.left c.hom.left compatibility h a.hom a.finiteFibers
      (t).finiteFibers (tb).finiteFibers (ab).finiteFibers htor S.property.torsionUnits
      T.property.torsionUnits Z.property.torsionUnits (duals b) (duals c) (duals (c ≫ b))
      Z.property.pairAdditivity U.obj V.obj x' eta' hfixT hfixD
  · exact (Equiv.apply_symm_apply (pointedEquiv V hZ a) _).symm

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
