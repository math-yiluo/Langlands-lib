import Langlands.Shimura.PEL.HarrisKottwitzCoefficientFrameLifts

/-! # Framed representatives at points of a Harris level

A geometric point factors through the actual open component that contains it.
The pointed representing equivalence for that component gives an abelian
scheme representative with a frame at the given geometric point.
-/

open CategoryTheory AlgebraicGeometry

noncomputable section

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
local notation "component" => componentCMBase D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality

variable {Ω : Type} [Field Ω] [IsAlgClosed Ω]
  {β : Spec (.of Ω) ⟶ Spec (.of F)}

local notation "FieldBase" => cmConnectedFieldTest D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality β
local notation "cΩ" => _root_.ConnectedComponents.mk (Classical.arbitrary (Spec (.of Ω)))

section Component

variable {B : DisBases} (p : Spec (.of Ω) ⟶ B.obj.left) (hp : p ≫ B.obj.hom = β)

/-- The factor of the geometric point through its actual connected component,
viewed as a map of admissible bases. -/
def cmHarrisPointComponentMap : FieldBase ⟶ component B (componentMap p cΩ) := by
  let e := componentInclusionIso (Spec (.of Ω)) cΩ
  let k := e.inv ≫ componentHomTo p cΩ (componentMap p cΩ) rfl
  have hk : k ≫ componentι B.obj.left (componentMap p cΩ) = p := by
    change (e.inv ≫ componentHomTo p cΩ (componentMap p cΩ) rfl) ≫
      componentι B.obj.left (componentMap p cΩ) = p
    rw [Category.assoc, componentHomTo_ι, ← componentInclusionIso_hom, Iso.inv_hom_id_assoc]
  refine ObjectProperty.homMk (Over.homMk k ?_)
  change k ≫ componentι B.obj.left (componentMap p cΩ) ≫ B.obj.hom = β
  rw [← Category.assoc, hk, hp]

local notation "f" => cmHarrisPointComponentMap D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality p hp

omit [IsCMField F] [IsScalarTower ℚ F A] [IsAlgClosed Ω] in
@[reassoc]
theorem cmHarrisPointComponentMap_ι :
    (f).hom.left ≫ componentι B.obj.left (componentMap p cΩ) = p := by
  change ((componentInclusionIso (Spec (.of Ω)) cΩ).inv ≫
    componentHomTo p cΩ (componentMap p cΩ) rfl) ≫
      componentι B.obj.left (componentMap p cΩ) = p
  rw [Category.assoc, componentHomTo_ι, ← componentInclusionIso_hom, Iso.inv_hom_id_assoc]

omit [IsCMField F] [IsScalarTower ℚ F A] [IsAlgClosed Ω] in
/-- Precomposition fixing the original point also fixes its component map. -/
theorem cmHarrisPointComponentMap_fixed
    (g : Spec (.of Ω) ⟶ Spec (.of Ω)) (hg : g ≫ p = p) :
    g ≫ (f).hom.left = (f).hom.left := by
  let j := componentι B.obj.left (componentMap p cΩ)
  let k : Spec (.of Ω) ⟶ componentScheme B.obj.left (componentMap p cΩ) := (f).hom.left
  have hk : k ≫ j = p := cmHarrisPointComponentMap_ι D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality p hp
  change g ≫ k = k
  apply (cancel_mono j).mp
  rw [Category.assoc, hk, hg]

/-- The inclusion of the connected component considered as a map of
componentwise admissible bases. -/
def cmHarrisComponentInclusion (B : DisBases) (c : _root_.ConnectedComponents B.obj.left)
    (hX : componentwise (component B c).obj) :
    (⟨(component B c).obj, hX⟩ : DisBases) ⟶ B :=
  ObjectProperty.homMk (Over.homMk (componentι B.obj.left c) rfl)

end Component

section Representative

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

local notation "levelSubgroup" U:max => ((hodgeLevelFunctor D C).obj U).toSubgroup
variable (R : ∀ U : SmallCMLevel D,
  CMLevelRepresentation D C preservation composition unitCoherence associativity
    comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor U)

local notation "pointedEquiv" R:max => representedCMPointedHomEquiv D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor R
local notation "classAt" X:max t:max => HarrisNumericalWeilLevel.classOf D C hΦ preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  (D.harrisTaylorReflexStructure C (X).obj.hom) compatibility h (t).hom (t).finiteFibers htor
  (X).property.torsionUnits (X).property.pairAdditivity L (X).obj.hom

set_option maxHeartbeats 2600000 in
/-- Present the actual represented map by a polarized abelian scheme with its
numerical conditions and a frame of its invariant orbit at the point. -/
def cmHarrisFramedRepresentative (U : SmallCMLevel D) {X : Bases}
    (hX : componentwise X.obj) (t : HarrisGeometricPoint X.obj.left)
    (b : asDis X hX ⟶ (R U).base) :
    letI := auxiliaryStarRing D C
    Σ x : (DataAt X t) U.obj,
      letI := rightAt x.1 t.hom
      {eta : FrameAt x.1 t.hom //
        RightOrbit.mk (levelSubgroup U.obj) eta = x.2.val ∧
          ∃ (hx : (Good X) x.1) (hn : (Numerical X) x.1),
            (classAt X t) x hx hn = (pointedEquiv R) U hX t b} := by
  let := auxiliaryStarRing D C
  let q := (pointedEquiv R) U hX t b
  let repr := Classical.indefiniteDescription _
    (HarrisNumericalWeilLevel.classOf_surjective D C hΦ preservation composition unitCoherence
      associativity comparison symmetry stability square universality
      (D.harrisTaylorReflexStructure C X.obj.hom) compatibility h t.hom t.finiteFibers htor
      X.property.torsionUnits X.property.pairAdditivity L X.obj.hom q)
  let x := repr.val
  let := rightAt x.1 t.hom
  let frame := Classical.indefiniteDescription
    (fun eta => RightOrbit.mk (levelSubgroup U.obj) eta = x.2.val)
    (Quotient.exists_rep x.2.val)
  exact ⟨x, ⟨frame.val, frame.property, repr.property⟩⟩

end Representative

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
