import Langlands.Shimura.PEL.HarrisKottwitzRepresentedFramedSublevelPrecomposition

/-! # Framed Harris sublevel lifts over a fixed coarse point -/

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

local notation "moveRep" X:max => HarrisTaylorLieWeilLevel.pointMapRepresentative D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  compatibility h htor (X).property.torsionUnits
local notation "representedLift" => representedCMFramedSublevelMap D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor R

variable {S T Z : Bases} (b : T ⟶ S) (c : Z ⟶ T) (a : HarrisGeometricPoint Z.obj.left)

local notation "t" => a.comp c.hom.left
local notation "tb" => (t).comp b.hom.left
local notation "ab" => a.comp (c ≫ b).hom.left
local notation "pointFrame" P:max => Tate.weilAdelicFramePointEq preservation composition
  unitCoherence associativity comparison symmetry stability (P).hasDual (P).geometry
  (P).inversePoincare (P).evaluation compatibility (P).polarization h (P).actionObj.action A
  (D.harrisHodgePELForm C)
local notation "pointData" => levelDataPointEq D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality compatibility h htor
  S.property.torsionUnits
local notation "sublevel" B₁:max B₂:max f:max s:max =>
  framedSublevelPointLift D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor (f).hom.left (s).hom
  ((s).comp (f).hom.left).finiteFibers (s).finiteFibers (B₁).property.torsionUnits
  (B₂).property.torsionUnits (duals f)
local notation "directFine" => directFramedSublevelPointLift D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability b.hom.left c.hom.left compatibility h a.hom a.finiteFibers (tb).finiteFibers
  (ab).finiteFibers htor S.property.torsionUnits Z.property.torsionUnits (duals (c ≫ b))
local notation "assocEq" => Category.assoc a.hom c.hom.left b.hom.left
local notation "compEq" e:max => (assocEq).trans
  (congrArg (fun f : Z ⟶ S => a.hom ≫ f.hom.left) e)

omit [IsCMField F] [IsScalarTower ℚ F A] in
private theorem directFramedSublevelPointLift_eq_of_comp_eq {d : Z ⟶ S} (e : c ≫ b = d)
    {U V : HarrisLevel D} (x : (DataAt S (tb)) U) :
    letI := auxiliaryStarRing D C
    letI := rightAt x.1 ((ab).hom)
    letI := monAt x.1 S (ab)
    letI := commAt x.1 S (ab)
    letI := rightAt x.1 ((a.comp d.hom.left).hom)
    letI := monAt x.1 S (a.comp d.hom.left)
    letI := commAt x.1 S (a.comp d.hom.left)
    ∀ (eta : FrameAt x.1 ((tb).hom)),
      let etaD : FrameAt x.1 ((ab).hom) := (pointFrame x.1) (assocEq) eta
      let eta' : FrameAt x.1 ((a.comp d.hom.left).hom) := (pointFrame x.1) (compEq e) eta
      ∀ (hfixD : ∀ σ : FundamentalGroup a.hom a.finiteFibers,
        fundamentalGroupMap (c ≫ b).hom.left a.hom (ab).hom rfl a.finiteFibers (ab).finiteFibers σ •
          RightOrbit.mk (levelSubgroup V) etaD = RightOrbit.mk (levelSubgroup V) etaD)
      (hfix : ∀ σ : FundamentalGroup a.hom a.finiteFibers,
        fundamentalGroupMap d.hom.left a.hom (a.comp d.hom.left).hom rfl a.finiteFibers
          (a.comp d.hom.left).finiteFibers σ •
            RightOrbit.mk (levelSubgroup V) eta' = RightOrbit.mk (levelSubgroup V) eta'),
        directFine U V x eta hfixD =
          (sublevel S Z d a) (pointData (compEq e) (tb).finiteFibers (a.comp d.hom.left).finiteFibers U x)
            eta' hfix := by
  subst d
  intro eta etaD eta' hfixD hfix
  rfl

variable {X Y : Bases} (f : Y ⟶ X) (g : Y ⟶ Y) (j : HarrisGeometricPoint Y.obj.left)

local notation "jg" => j.comp g.hom.left
local notation "jf" => j.comp f.hom.left
local notation "jgf" => (jg).comp f.hom.left
local notation "jfg" => j.comp (g ≫ f).hom.left
local notation "pushed" path:max => pathPushforward f.hom.left (jf).finiteFibers (jgf).finiteFibers path
local notation "fixEq" e:max => (Category.assoc j.hom g.hom.left f.hom.left).trans
  (congrArg (fun k : Y ⟶ X => j.hom ≫ k.hom.left) e)
local notation "transFrameX" P:max => Tate.weilAdelicFrameTransport preservation composition
  unitCoherence associativity comparison symmetry stability compatibility rationalWeilGeometricTransport
  (P).hasDual (P).geometry (P).inversePoincare (P).evaluation (P).polarization h
  (P).actionObj.action A (D.harrisHodgePELForm C) htor X.property.torsionUnits

/-- Transport a coarse frame along a pushed path whose endpoints give the same
point on the coarse base. -/
def cmFrameTransportAtFixedPoint (e : g ≫ f = f)
    (path : fiberFunctor j.hom j.finiteFibers ≅ fiberFunctor (jg).hom (jg).finiteFibers)
    (P : PositivePolarizedAction D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality (S := X.obj.left)) :
    letI := auxiliaryStarRing D C
    FrameAt P ((jf).hom) → FrameAt P ((jf).hom) := by
  let := auxiliaryStarRing D C
  intro eta
  exact (pointFrame P) (fixEq e) ((transFrameX P) (pushed path) eta)

set_option maxHeartbeats 3200000 in
/-- If a base endomorphism fixes the coarse point, precomposition of the finer
lift is the finer lift of the transported coarse frame at that same point. -/
theorem representedCMFramedSublevelMap_precomp_fixed {U V : SmallCMLevel D}
    (hY : componentwise Y.obj) (e : g ≫ f = f)
    (path : fiberFunctor j.hom j.finiteFibers ≅ fiberFunctor (jg).hom (jg).finiteFibers)
    (x : (DataAt X (jf)) U.obj) :
    letI := auxiliaryStarRing D C
    letI := rightAt x.1 ((jf).hom)
    letI := monAt x.1 X (jf)
    letI := commAt x.1 X (jf)
    letI := rightAt x.1 ((jgf).hom)
    letI := monAt x.1 X (jgf)
    letI := commAt x.1 X (jgf)
    letI := rightAt x.1 ((jfg).hom)
    letI := monAt x.1 X (jfg)
    letI := commAt x.1 X (jfg)
    ∀ (eta : FrameAt x.1 ((jf).hom))
      (hfixS : ∀ σ : FundamentalGroup j.hom j.finiteFibers,
        fundamentalGroupMap f.hom.left j.hom (jf).hom rfl j.finiteFibers (jf).finiteFibers σ •
          RightOrbit.mk (levelSubgroup V.obj) eta = RightOrbit.mk (levelSubgroup V.obj) eta),
      let eta' : FrameAt x.1 ((jgf).hom) := (transFrameX x.1) (pushed path) eta
      let etaD : FrameAt x.1 ((jfg).hom) :=
        (pointFrame x.1) (Category.assoc j.hom g.hom.left f.hom.left) eta'
      let etaL : FrameAt x.1 ((jf).hom) := cmFrameTransportAtFixedPoint D C preservation composition unitCoherence
        associativity comparison symmetry stability square universality compatibility h htor
        f g j e path x.1 eta
      ∀ (_ : ∀ σ : FundamentalGroup (jg).hom (jg).finiteFibers,
        fundamentalGroupMap f.hom.left (jg).hom (jgf).hom rfl (jg).finiteFibers (jgf).finiteFibers σ •
          RightOrbit.mk (levelSubgroup V.obj) eta' = RightOrbit.mk (levelSubgroup V.obj) eta')
      (_ : ∀ σ : FundamentalGroup j.hom j.finiteFibers,
        fundamentalGroupMap (g ≫ f).hom.left j.hom (jfg).hom rfl j.finiteFibers (jfg).finiteFibers σ •
          RightOrbit.mk (levelSubgroup V.obj) etaD = RightOrbit.mk (levelSubgroup V.obj) etaD)
      (hfixL : ∀ σ : FundamentalGroup j.hom j.finiteFibers,
        fundamentalGroupMap f.hom.left j.hom (jf).hom rfl j.finiteFibers (jf).finiteFibers σ •
          RightOrbit.mk (levelSubgroup V.obj) etaL = RightOrbit.mk (levelSubgroup V.obj) etaL),
      let y := (sublevel X Y f j) x eta hfixS
      let yL := (sublevel X Y f j) x etaL hfixL
      ∀ (hy : (Good Y) y.1) (hny : (Numerical Y) y.1),
        (ObjectProperty.homMk g.hom : asDis Y hY ⟶ asDis Y hY) ≫ representedLift j V hY y hy hny =
          representedLift j V hY yL hy hny := by
  let := auxiliaryStarRing D C
  intro eta hfixS eta' etaD etaL hfixT hfixD hfixL y yL hy hny
  let x' := (moveRep X) (pushed path) U.obj x
  let w := directFramedSublevelPointLift D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability f.hom.left g.hom.left compatibility h j.hom j.finiteFibers
    (jgf).finiteFibers (jfg).finiteFibers htor X.property.torsionUnits Y.property.torsionUnits
    (duals (g ≫ f)) U.obj V.obj x' eta' hfixD
  have hwL : w = yL := by
    trans (sublevel X Y f j)
      (levelDataPointEq D C preservation composition unitCoherence associativity comparison symmetry
        stability square universality compatibility h htor X.property.torsionUnits (fixEq e)
        (jgf).finiteFibers (jf).finiteFibers U.obj x') etaL hfixL
    · exact directFramedSublevelPointLift_eq_of_comp_eq D C preservation composition
        unitCoherence associativity comparison symmetry stability square universality dualityNaturality
        polarizationStability compatibility h htor f g j e x' eta' hfixD hfixL
    · rfl
  have hw : (Good Y) w.1 := by rw [hwL]; exact hy
  have hnw : (Numerical Y) w.1 := by rw [hwL]; exact hny
  rw [representedCMFramedSublevelMap_precomp D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor R f g j j hY hY path x eta hfixS hfixT hfixD hy hny hw hnw]
  change (pointedEquiv V hY j).symm ((classAt Y j) w hw hnw) =
    (pointedEquiv V hY j).symm ((classAt Y j) yL hy hny)
  apply congrArg (pointedEquiv V hY j).symm
  exact numericalClassOf_congr D C preservation composition unitCoherence associativity
    comparison symmetry stability square universality compatibility h htor Y.obj.hom j.hom
    j.finiteFibers Y.property.torsionUnits Y.property.pairAdditivity hwL hw hy hnw hny

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
