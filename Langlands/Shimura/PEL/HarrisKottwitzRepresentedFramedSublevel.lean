import Langlands.Shimura.PEL.HarrisKottwitzFramedSublevelPointLift
import Langlands.Shimura.PEL.HarrisKottwitzRepresentedPointedHom
import Langlands.Shimura.PEL.HarrisTaylorCMUniversalClass

/-! # Represented morphisms from framed Harris sublevel lifts -/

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
local notation "baseTower" => representedCMBaseTower D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor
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

variable {S T : Bases} (t : HarrisGeometricPoint T.obj.left)

/-- Realize a polarized representative by its morphism to the Harris level scheme. -/
def representedCMFramedSublevelMap (V : SmallCMLevel D) (hT : componentwise T.obj)
    (y : (DataAt T t) V.obj) (hy : (Good T) y.1) (hny : (Numerical T) y.1) :
    asDis T hT ⟶ (R V).base :=
  (pointedEquiv V hT t).symm ((classAt T t) y hy hny)

variable (f : T ⟶ S)

local notation "s" => t.comp f.hom.left
local notation "sublevel" => framedSublevelPointLift D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor f.hom.left t.hom (s).finiteFibers t.finiteFibers
  S.property.torsionUnits T.property.torsionUnits (duals f)

/-- The framed sublevel representative gives a morphism to the finer Harris level.
Forgetting level recovers the composite of the given base and coarse-level maps. -/
theorem exists_representedCMFramedSublevelMap {U V : SmallCMLevel D}
    (hle : V.obj.subgroup ≤ U.obj.subgroup)
    (hS : componentwise S.obj) (hT : componentwise T.obj)
    (g : asDis S hS ⟶ (R U).base) (x : (DataAt S (s)) U.obj)
    (hx : (Good S) x.1) (hn : (Numerical S) x.1)
    (hclass : pointedEquiv U hS (s) g = (classAt S (s)) x hx hn) :
    letI := auxiliaryStarRing D C
    letI := rightAt x.1 ((s).hom)
    letI := monAt x.1 S (s)
    letI := commAt x.1 S (s)
    ∀ (eta : FrameAt x.1 ((s).hom)), RightOrbit.mk (levelSubgroup U.obj) eta = x.2.val →
      ∀ (hfix : ∀ σ : FundamentalGroup t.hom t.finiteFibers,
          fundamentalGroupMap f.hom.left t.hom (s).hom rfl t.finiteFibers (s).finiteFibers σ •
            RightOrbit.mk (levelSubgroup V.obj) eta = RightOrbit.mk (levelSubgroup V.obj) eta),
        let y : (DataAt T t) V.obj := sublevel x eta hfix
        ∃ (hy : (Good T) y.1) (hny : (Numerical T) y.1) (k : asDis T hT ⟶ (R V).base),
          k ≫ (baseTower R).map (smallCMInclusion D hle) =
            (ObjectProperty.homMk f.hom : asDis T hT ⟶ asDis S hS) ≫ g ∧
          pointedEquiv V hT t k = (classAt T t) y hy hny := by
  let := auxiliaryStarRing D C
  intro eta heta hfix
  let y : (DataAt T t) V.obj := sublevel x eta hfix
  obtain ⟨hy, hny, hpull⟩ := geometricFamilyPointPullback_classOf D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor f.hom.left S.obj.hom T.obj.hom (Over.w f.hom)
    S.property.lieNaturality S.property.torsionUnits T.property.torsionUnits (duals f)
    S.property.pairAdditivity T.property.pairAdditivity t x hx hn
  let k := representedCMFramedSublevelMap D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor R t V hT y hy hny
  have hk : pointedEquiv V hT t k = (classAt T t) y hy hny := Equiv.apply_symm_apply _ _
  refine ⟨hy, hny, k, ?_, hk⟩
  apply (pointedEquiv U hT t).injective
  rw [representedCMPointedHomEquiv_map, hk, representedCMPointedHomEquiv_comp, hclass, hpull]
  have hdata := framedSublevelPointLift_forget D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor f.hom.left t.hom (s).finiteFibers t.finiteFibers
    S.property.torsionUnits T.property.torsionUnits (duals f) hle x eta heta hfix
  exact numericalClassOf_congr D C preservation composition unitCoherence associativity
    comparison symmetry stability square universality compatibility h htor T.obj.hom t.hom
    t.finiteFibers T.property.torsionUnits T.property.pairAdditivity hdata hy hy hny hny

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
