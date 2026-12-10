import Langlands.Shimura.PEL.HarrisKottwitzFieldAutomorphismSublevel

/-! # Transporters acting on framed lifts over an algebraically closed field -/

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
local notation "hΦ" => isCMSection_harrisCMSection E (algebraMap L F) τ₀
local notation "levelSubgroup" U:max => ((hodgeLevelFunctor D C).obj U).toSubgroup
local notation "Hsim" => ScalarExtensionSimilitudes A A (Global.FiniteAdeles ℚ)
  (D.harrisHodgePELForm C)
local notation "rightAt" P:max s:max => Tate.weilAdelicFrameRightAction preservation composition
  unitCoherence associativity comparison symmetry stability (P).hasDual (P).geometry
  (P).inversePoincare (P).evaluation compatibility (P).polarization h (P).actionObj.action A
  (D.harrisHodgePELForm C) s
local notation "FrameAt" P:max s:max => Tate.WeilAdelicFrame preservation composition
  unitCoherence associativity comparison symmetry stability (P).hasDual (P).geometry
  (P).inversePoincare (P).evaluation compatibility (P).polarization h (P).actionObj.action A
  (D.harrisHodgePELForm C) s
local notation "DataAt" X:max t:max => HarrisLevelData D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality compatibility h
  (t).hom (t).finiteFibers htor (X).property.torsionUnits
local notation "Good" X:max => PositiveObjectCondition D C hΦ preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  (D.harrisTaylorReflexStructure C (X).obj.hom)
local notation "Numerical" X:max => HarrisNumericalWeilLevel.NumericalObjectCondition D C
  preservation composition unitCoherence associativity comparison symmetry stability square
  universality L (X).obj.hom

variable {Ω : Type} [Field Ω] [IsAlgClosed Ω] {β : Spec (.of Ω) ⟶ Spec (.of F)}

local notation "FieldBase" => cmConnectedFieldTest D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality β
local notation "j" => HarrisGeometricPoint.identity Ω
local notation "DataField" => HarrisLevelData D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality compatibility h
  (j).hom (j).finiteFibers htor (FieldBase).property.torsionUnits
  (hμfin := (FieldBase).property.muFinite) (hμet := (FieldBase).property.muEtale)
local notation "mapRep" => HarrisNumericalWeilLevel.mapRepresentative D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality compatibility h
  (j).hom (j).finiteFibers htor (FieldBase).property.torsionUnits
  (hμfin := (FieldBase).property.muFinite) (hμet := (FieldBase).property.muEtale)

variable {X : Bases} (f : FieldBase ⟶ X)

local notation "jf" => (j).comp f.hom.left
local notation "fieldSublevel" => cmFieldFramedSublevelLift D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor f
local notation "duals" => unpointedPullbackDualData D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality f
local notation "frameBC" P:max W:max => Tate.weilAdelicFrameBaseChange f.hom.left
  (P).actionObj.abelianScheme preservation composition unitCoherence associativity comparison
  symmetry stability universality (P).hasDual (P).geometry (P).inversePoincare (P).evaluation
  (W).hasDual (W).geometry (W).inversePoincare (W).evaluation compatibility (P).polarization h
  (P).actionObj.action A (D.harrisHodgePELForm C) (j).hom
local notation "frameBCRight" P:max W:max => Tate.weilAdelicFrameBaseChange_right f.hom.left
  (P).actionObj.abelianScheme preservation composition unitCoherence associativity comparison
  symmetry stability universality (P).hasDual (P).geometry (P).inversePoincare (P).evaluation
  (W).hasDual (W).geometry (W).inversePoincare (W).evaluation compatibility (P).polarization h
  (P).actionObj.action A (D.harrisHodgePELForm C) (j).hom
local notation "pullLam" P:max W:max => canonicalDualValuedBaseChange f.hom.left
  (P).actionObj.abelianScheme preservation composition unitCoherence associativity comparison
  symmetry stability universality (P).hasDual (P).geometry (P).inversePoincare (P).evaluation
  (W).hasDual (W).geometry (W).inversePoincare (W).evaluation (P).polarization
local notation "rightB" P:max W:max => Tate.weilAdelicFrameRightAction preservation composition
  unitCoherence associativity comparison symmetry stability (W).hasDual (W).geometry
  (W).inversePoincare (W).evaluation compatibility (pullLam P W) h
  ((rationalBaseChangeEnd f.hom.left (P).actionObj.abelianScheme).comp (P).actionObj.action)
  A (D.harrisHodgePELForm C) (j).hom

omit [IsCMField F] [IsScalarTower ℚ F A] in
/-- A transporter on finer-level representatives precomposes the source frame
by the element of the induced transporter on Weil-compatible orbits. -/
theorem cmFieldFramedSublevelLift_map {U V V' : HarrisLevel D} (k : V ⟶ V')
    (x : (DataAt X jf) U) :
    letI := auxiliaryStarRing D C
    letI := rightAt x.1 ((jf).hom)
    ∀ eta : FrameAt x.1 ((jf).hom),
      mapRep k (fieldSublevel x eta) =
        fieldSublevel x (right (G := Hsim) eta ((hodgeLevelFunctor D C).map k).element) := by
  let := auxiliaryStarRing D C
  let := rightAt x.1 ((jf).hom)
  intro eta
  let k' := (hodgeLevelFunctor D C).map k
  let W := duals x.1
  let := rightB x.1 W
  let e := frameBC x.1 W
  refine Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))
  change RightOrbit.translate (G := Hsim) k'.element k'.respects
      (RightOrbit.mk (levelSubgroup V) (e.symm eta)) =
    RightOrbit.mk (levelSubgroup V') (e.symm (right (G := Hsim) eta k'.element))
  rw [RightOrbit.translate_mk]
  apply congrArg (RightOrbit.mk (G := Hsim) (levelSubgroup V'))
  apply e.injective
  exact ((frameBCRight x.1 W) (e.symm eta) k'.element).trans (by
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply])

variable (R : ∀ U : SmallCMLevel D,
  CMLevelRepresentation D C preservation composition unitCoherence associativity
    comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor U)

local notation "pointedEquiv" => representedCMPointedHomEquiv D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor R
local notation "representedLift" => representedCMFramedSublevelMap D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor R (T := FieldBase) j
local notation "baseTower" => representedCMBaseTower D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor R
local notation "classAt" => HarrisNumericalWeilLevel.classOf D C hΦ preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  (D.harrisTaylorReflexStructure C (FieldBase).obj.hom) compatibility h (j).hom (j).finiteFibers htor
  (FieldBase).property.torsionUnits (FieldBase).property.pairAdditivity L (FieldBase).obj.hom
  (hμfin := (FieldBase).property.muFinite) (hμet := (FieldBase).property.muEtale)

/-- The morphism to the finer level obtained by realizing the field lift of a frame. -/
def representedCMFieldFramedSublevelMap {U : SmallCMLevel D}
    (V : SmallCMLevel D) (hField : componentwise (FieldBase).obj)
    (x : (DataAt X jf) U.obj) :
    letI := auxiliaryStarRing D C
    ∀ eta : FrameAt x.1 ((jf).hom),
      let y : DataField V.obj := fieldSublevel x eta
      (Good FieldBase) y.1 → (Numerical FieldBase) y.1 → (asDis FieldBase hField ⟶ (R V).base) :=
  fun eta hy hny => representedLift V hField (fieldSublevel x eta) hy hny

local notation "fieldMap" => representedCMFieldFramedSublevelMap D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor f R

/-- A level morphism sends the field point of a frame to the field point
of the corresponding right translate. -/
theorem representedCMFramedSublevelMap_comp_transporter {U V V' : SmallCMLevel D}
    (k : V ⟶ V') (hField : componentwise (FieldBase).obj) (x : (DataAt X jf) U.obj) :
    letI := auxiliaryStarRing D C
    letI := rightAt x.1 ((jf).hom)
    ∀ eta : FrameAt x.1 ((jf).hom),
      let y : DataField V.obj := fieldSublevel x eta
      let eta' := right (G := Hsim) eta ((hodgeLevelFunctor D C).map k.hom).element
      ∀ (hy : (Good FieldBase) y.1) (hny : (Numerical FieldBase) y.1),
        fieldMap V hField x eta hy hny ≫ (baseTower).map k =
          fieldMap V' hField x eta' hy hny := by
  let := auxiliaryStarRing D C
  let := rightAt x.1 ((jf).hom)
  intro eta y eta' hy hny
  let y' : DataField V'.obj := fieldSublevel x eta'
  apply (pointedEquiv V' hField j).injective
  unfold representedCMFieldFramedSublevelMap
  rw [representedCMPointedHomEquiv_map]
  simp only [representedCMFramedSublevelMap, Equiv.apply_symm_apply]
  change classAt (mapRep k.hom y) hy hny = classAt y' hy hny
  have hdata := cmFieldFramedSublevelLift_map D C preservation composition unitCoherence associativity
    comparison symmetry stability square universality dualityNaturality polarizationStability
    compatibility h htor f k.hom x eta
  exact numericalClassOf_congr D C preservation composition unitCoherence associativity
    comparison symmetry stability square universality compatibility h htor (FieldBase).obj.hom
    (j).hom (j).finiteFibers (FieldBase).property.torsionUnits (FieldBase).property.pairAdditivity
    (hμfinT := (FieldBase).property.muFinite) (hμetT := (FieldBase).property.muEtale)
    hdata hy hy hny hny

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
