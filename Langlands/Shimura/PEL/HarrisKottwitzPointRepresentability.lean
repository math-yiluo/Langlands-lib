import Langlands.Shimura.PEL.HarrisTaylorCMSchemeSurjectivity
import Langlands.Shimura.PEL.HarrisTaylorCMNormalActions

/-! # Represented Harris CM levels at a geometric point -/

noncomputable section

open CategoryTheory AlgebraicGeometry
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
  (existence : RelativeDualSchemeExistenceStatement.{0})
  (geometry : RelativeDualSchemeGeometryStatement.{0})
  {Ω : Type} [Field Ω] (p : Spec (CommRingCat.of Ω) ⟶ Spec (.of F))

local notation "Bases" => AdmissibleCMBaseCategory D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
local notation "admissible" => AdmissibleCMBase D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
local notation "testBase" => cmGeometricTestBase D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  existence geometry p

include existence geometry in
omit [IsCMField F] [IsScalarTower ℚ F A] in
/-- The field spectrum is an admissible connected CM base by relative dual geometry. -/
theorem admissibleCMFieldBase : admissible (Over.mk p) := by
  let : IsLocallyNoetherian (Over.mk p).left :=
    show IsLocallyNoetherian (Spec (CommRingCat.of Ω)) from inferInstance
  let : ConnectedSpace (Over.mk p).left :=
    show ConnectedSpace (Spec (CommRingCat.of Ω)) from inferInstance
  exact (admissibleCMBase_iff_dualGeometry D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality (Over.mk p)).mpr
      (fun B => ⟨existence _ B, geometry _ B (existence _ B)⟩)

local notation "hp" => admissibleCMFieldBase D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality existence geometry p

variable [IsAlgClosed Ω]

/-- The pointed normalized classes of the identity geometric point of the field spectrum. -/
def cmFieldPointClassTower : HarrisLevel D ⥤ Type 1 :=
  letI : ∀ k : GroupScheme.Tate.Index (fun _ => True),
      IsFinite (mu (Spec (CommRingCat.of Ω)) k.val).X.hom := (hp).muFinite
  letI : ∀ k : GroupScheme.Tate.Index (fun _ => True),
      Etale (mu (Spec (CommRingCat.of Ω)) k.val).X.hom := (hp).muEtale
  geometricClassTower D C preservation composition unitCoherence associativity comparison
    symmetry stability square universality p compatibility h htor (hp).torsionUnits
    (hp).pairAdditivity ⟨Ω, 𝟙 _⟩

local notation "pointClasses" => cmFieldPointClassTower D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  compatibility h htor existence geometry p
local notation "disconnectedClasses" => disconnectedClassTower D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  compatibility h htor

private def fieldPointEvaluationIso : disconnectedClasses testBase ≅ pointClasses := by
  let c : _root_.ConnectedComponents (Spec (CommRingCat.of Ω)) :=
    .mk (Classical.arbitrary _)
  let X : Bases := ⟨Over.mk p, hp⟩
  let a : HarrisGeometricPoint X.obj.left := ⟨Ω, 𝟙 _⟩
  exact disconnectedClassTowerConnectedIso D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor testBase hp c ≪≫
    unpointedClassTowerEvaluationIso D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality
      compatibility h htor X a

local notation "evaluationIso" => fieldPointEvaluationIso D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor existence geometry p
local notation "baseTower" => representedCMBaseTower D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor
local notation "schemes" => representedCMSchemeTower D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor

variable (R : ∀ U : SmallCMLevel D,
  CMLevelRepresentation D C preservation composition unitCoherence associativity
    comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor U)

private def fieldPointHomEquiv (U : SmallCMLevel D) :
    {f : Spec (CommRingCat.of Ω) ⟶ (schemes R).obj U // f ≫ (R U).base.obj.hom = p} ≃
      (testBase ⟶ (baseTower R).obj U) where
  toFun f := ObjectProperty.homMk (Over.homMk f.val f.property)
  invFun f := ⟨f.hom.left, Over.w f.hom⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Maps from the field spectrum over the CM field are equivalent to pointed
normalized classes at its identity geometric point. -/
def representedCMFieldPointEquiv (U : SmallCMLevel D) :
    {f : Spec (CommRingCat.of Ω) ⟶ (schemes R).obj U // f ≫ (R U).base.obj.hom = p} ≃
      (pointClasses).obj U.obj :=
  (fieldPointHomEquiv D C preservation composition unitCoherence associativity comparison
    symmetry stability square universality dualityNaturality polarizationStability
    compatibility h htor existence geometry p R U).trans
      (Equiv.ulift.symm.trans (((R U).represents.app (Opposite.op testBase)).toEquiv.trans
        ((evaluationIso).app U.obj).toEquiv))

local notation "pointEquiv" => representedCMFieldPointEquiv D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor existence geometry p R

/-- Postcomposition by an actual level map acts by the original transporter on
the pointed classes. -/
theorem representedCMFieldPointEquiv_map {U V : SmallCMLevel D} (k : U ⟶ V)
    (f : {f : Spec (CommRingCat.of Ω) ⟶ (schemes R).obj U // f ≫ (R U).base.obj.hom = p}) :
    pointEquiv V ⟨f.val ≫ (schemes R).map k, by
      rw [Category.assoc, representedCMSchemeTower_over]
      exact f.property⟩ = (pointClasses).map k.hom (pointEquiv U f) := by
  let x : testBase ⟶ (baseTower R).obj U :=
    ObjectProperty.homMk (Over.homMk f.val f.property)
  change (evaluationIso).hom.app V.obj ((R V).represents.hom.app (Opposite.op testBase)
      (ULift.up (x ≫ (baseTower R).map k))) =
    (pointClasses).map k.hom ((evaluationIso).hom.app U.obj
      ((R U).represents.hom.app (Opposite.op testBase) (ULift.up x)))
  rw [representedCMBaseTower_map_classes]
  exact (evaluationIso).hom.naturality_apply k.hom
    ((R U).represents.hom.app (Opposite.op testBase) (ULift.up x))

variable (U V : SmallCMLevel D) (hVU : V.obj.subgroup ≤ U.obj.subgroup)
  [(V.obj.subgroup.subgroupOf U.obj.subgroup).Normal]

local notation "schemeAction" => representedCMNormalQuotientAction D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor R U V hVU

/-- On pointed classes a residual quotient representative acts by the inverse
transporter of the original level category. -/
theorem representedCMFieldPointEquiv_normalTranslate (g : U.obj.subgroup)
    (f : {f : Spec (CommRingCat.of Ω) ⟶ (schemes R).obj V // f ≫ (R V).base.obj.hom = p}) :
    pointEquiv V ⟨f.val ≫ ((schemeAction).ρ (QuotientGroup.mk g)).asHom, by
      rw [Category.assoc, representedCMNormalQuotientAction_over]
      exact f.property⟩ =
    (pointClasses).map (smallCMNormalInverseArrow D U V hVU g).hom (pointEquiv V f) :=
  representedCMFieldPointEquiv_map D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor existence geometry p R
    (smallCMNormalInverseArrow D U V hVU g) f

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
