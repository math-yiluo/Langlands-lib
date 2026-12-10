import Langlands.Shimura.PEL.HarrisKottwitzFieldSublevelTransporters
import Langlands.Shimura.PEL.HarrisTaylorCMNormalActions

/-! # The level element of field precomposition -/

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
local notation "asDis" X:max hX:max => (⟨(X).obj, hX⟩ : DisBases)
local notation "duals" => unpointedPullbackDualData D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
local notation "hΦ" => isCMSection_harrisCMSection E (algebraMap L F) τ₀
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

variable {Ω : Type} [Field Ω] [IsAlgClosed Ω]
  {β : Spec (.of Ω) ⟶ Spec (.of F)}

local notation "FieldBase" => cmConnectedFieldTest D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality β
local notation "j" => HarrisGeometricPoint.identity Ω
local notation "DataField" => HarrisLevelData D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality compatibility h
  (j).hom (j).finiteFibers htor (FieldBase).property.torsionUnits
  (hμfin := (FieldBase).property.muFinite) (hμet := (FieldBase).property.muEtale)

variable {X : Bases} (f : FieldBase ⟶ X)

local notation "jf" => (j).comp f.hom.left
local notation "levelSubgroup" U:max => ((hodgeLevelFunctor D C).obj U).toSubgroup
local notation "Hsim" => ScalarExtensionSimilitudes A A (Global.FiniteAdeles ℚ)
  (D.harrisHodgePELForm C)
local notation "scalarEquiv" => D.harrisFiniteAdelicScalarExtensionContinuousEquiv
  (D.harrisHodgePELUnit C) (D.harrisHodgePELUnit_skew C)

omit [IsCMField F] [IsScalarTower ℚ F A] in
/-- The monodromy translate of a frame representing an invariant coarse orbit
is a right translate by an element of the original coarse subgroup. -/
def cmFieldFrameMonodromyLevelElement {U : SmallCMLevel D}
    (x : (DataAt X jf) U.obj) (delta : FundamentalGroup (jf).hom (jf).finiteFibers) :
    letI := auxiliaryStarRing D C
    letI := rightAt x.1 ((jf).hom)
    letI := monAt x.1 X jf
    ∀ eta : FrameAt x.1 ((jf).hom),
      RightOrbit.mk (levelSubgroup U.obj) eta = x.2.val →
      {g : U.obj.subgroup //
        delta • eta =
          right (G := Hsim) eta (scalarEquiv (g : D.rationalInvolution.FiniteAdelicPointsᵐᵒᵖ))} := by
  let := auxiliaryStarRing D C
  let := rightAt x.1 ((jf).hom)
  let := monAt x.1 X jf
  let := commAt x.1 X jf
  intro eta heta
  refine Classical.indefiniteDescription _ ?_
  have hfixed : RightOrbit.mk (levelSubgroup U.obj) eta ∈
      MulAction.fixedPoints (FundamentalGroup (jf).hom (jf).finiteFibers)
        (RightOrbit (FrameAt x.1 ((jf).hom)) (levelSubgroup U.obj)) := by
    rw [heta]
    exact x.2.property
  obtain ⟨a, ha, hframe⟩ := (RightOrbit.mk_mem_fixedPoints (levelSubgroup U.obj) eta).mp hfixed delta
  let g := (scalarEquiv).symm a
  have hg : g ∈ U.obj.subgroup := (hodgeLevelFunctor_obj_mem D C U.obj g).mp (by
    simpa only [g, ContinuousMulEquiv.apply_symm_apply] using ha)
  exact ⟨⟨g, hg⟩, by simpa only [g, ContinuousMulEquiv.apply_symm_apply] using hframe⟩

variable (R : ∀ U : SmallCMLevel D,
  CMLevelRepresentation D C preservation composition unitCoherence associativity
    comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor U)

local notation "fieldSublevel" => cmFieldFramedSublevelLift D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor f
local notation "fieldMap" => representedCMFieldFramedSublevelMap D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor f R
local notation "baseTower" => representedCMBaseTower D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor R

/-- The lifts formed from a single frame are compatible with level forgetting. -/
theorem representedCMFramedSublevelMap_comp_inclusion {U V V' : SmallCMLevel D}
    (hle : V.obj.subgroup ≤ V'.obj.subgroup)
    (hField : componentwise (FieldBase).obj) (x : (DataAt X jf) U.obj) :
    letI := auxiliaryStarRing D C
    ∀ eta : FrameAt x.1 ((jf).hom),
      let y : DataField V.obj := fieldSublevel x eta
      ∀ (hy : (Good FieldBase) y.1) (hny : (Numerical FieldBase) y.1),
        fieldMap V hField x eta hy hny ≫ (baseTower).map (smallCMInclusion D hle) =
          fieldMap V' hField x eta hy hny := by
  let := auxiliaryStarRing D C
  intro eta y hy hny
  have h := representedCMFramedSublevelMap_comp_transporter D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor f R (smallCMInclusion D hle) hField x eta hy hny
  have hone : (smallCMInclusion D hle).hom.element = 1 := rfl
  simpa only [hodgeLevelFunctor_map_element, hone, map_one, right_one] using h

variable (σ : Spec (.of Ω) ≅ Spec (.of Ω)) (hβ : σ.hom ≫ β = β)
  (hf : σ.hom ≫ f.hom.left = f.hom.left)

local notation "gField" => (ObjectProperty.homMk (Over.homMk σ.hom hβ) : FieldBase ⟶ FieldBase)
local notation "fixPoint" => (show σ.hom ≫ (jf).hom = (jf).hom from by
  change σ.hom ≫ (𝟙 _ ≫ f.hom.left) = 𝟙 _ ≫ f.hom.left
  simpa only [Category.id_comp] using hf)
local notation "gamma" => pointPrecompositionAut (hs := (jf).finiteFibers) fixPoint

/-- The inverse-right deck arrow of the coarse monodromy element cancels
precomposition of the finer-level lift by the field automorphism. -/
theorem representedCMFramedSublevelMap_precomp_comp_deck {U V : SmallCMLevel D}
    (hle : V.obj.subgroup ≤ U.obj.subgroup) [(V.obj.subgroup.subgroupOf U.obj.subgroup).Normal]
    (hField : componentwise (FieldBase).obj) (x : (DataAt X jf) U.obj) (g : U.obj.subgroup) :
    letI := auxiliaryStarRing D C
    letI := rightAt x.1 ((jf).hom)
    letI := monAt x.1 X jf
    ∀ eta : FrameAt x.1 ((jf).hom),
      gamma • eta = right (G := Hsim) eta (scalarEquiv (g : D.rationalInvolution.FiniteAdelicPointsᵐᵒᵖ)) →
      let y : DataField V.obj := fieldSublevel x eta
      ∀ (hy : (Good FieldBase) y.1) (hny : (Numerical FieldBase) y.1),
        (ObjectProperty.homMk (gField).hom : asDis FieldBase hField ⟶ asDis FieldBase hField) ≫
            fieldMap V hField x eta hy hny ≫
            (baseTower).map (smallCMNormalInverseArrow D U V hle g) =
          fieldMap V hField x eta hy hny := by
  let := auxiliaryStarRing D C
  let := rightAt x.1 ((jf).hom)
  let := monAt x.1 X jf
  intro eta hframe y hy hny
  let k := smallCMNormalInverseArrow D U V hle g
  have hpre := representedCMFramedSublevelMap_precomp_fieldAutomorphism D C preservation
    composition unitCoherence associativity comparison symmetry stability square universality
    dualityNaturality polarizationStability compatibility h htor f σ hβ hf R
    (V := V) hField x eta hy hny
  have htrans := representedCMFramedSublevelMap_comp_transporter D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor f R k hField x (gamma • eta) hy hny
  refine (Category.assoc _ _ _).symm.trans
    ((congrArg (fun a => a ≫ (baseTower).map k) hpre).trans (htrans.trans ?_))
  have hframe' : right (G := Hsim) (gamma • eta) ((hodgeLevelFunctor D C).map k.hom).element = eta := by
    rw [hframe, hodgeLevelFunctor_map_element, show k.hom.element =
      (g : D.rationalInvolution.FiniteAdelicPointsᵐᵒᵖ)⁻¹ from rfl, map_inv, right_mul,
      mul_inv_cancel, right_one]
  exact congrArg (fun ξ => fieldMap V hField x ξ hy hny) hframe'

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
