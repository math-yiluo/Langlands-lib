import Langlands.Shimura.PEL.HarrisTaylorCMScaledLambdaComparison
import Langlands.Geometry.EtaleCoefficientDiagramStagePullback

/-! # Arithmetic transporter maps of Harris coefficient diagrams -/

noncomputable section

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField _root_.Algebra Langlands.AbelianScheme HarrisPolarizedWeilLevel
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules Langlands.Shimura.Coefficients
open Langlands.Geometry.EtaleDerivedSections Langlands.Geometry.EtaleInverseImage
open Langlands.Geometry Langlands.Geometry.EtaleGeometricDiagram
open _root_.AlgebraicGeometry _root_.CategoryTheory

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000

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

variable (q : CMRepresentabilityStatement D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor)

variable [Module.Finite ℚ A]
  {K : Type} [Field K] [NumberField K]
  {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)
  (ℓ : Global.FinitePlace ℚ)
  (existence : RelativeDualSchemeExistenceStatement.{0})
  (geometry : RelativeDualSchemeGeometryStatement.{0})
  (hRigid : ∀ U : SmallCMLevel D, CMGeometricCoarseRigidity D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    compatibility h htor U.obj)

local notation "Rcoeff" => HarrisCoefficientIntegers K ℓ
local notation "m" => harrisCoefficientPrime ℓ
local notation "hm" => harrisCoefficientPrime_ne_zero ℓ
local notation "systemAt" U:max => cmHarrisCoefficientSystem D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q U ρ ℓ m hm existence geometry
  (hRigid U)

local notation "schemes" => cmSchemeTower D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q

open Opposite

local notation "scaledBase" => (cmScaledLevelForget D ℓ ρ ⋙ schemes).op
local notation "scaledSchemes" => cmScaledSchemeDiagram D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q ℓ ρ
local notation "scaledCoefficients" => cmHarrisScaledCoefficientDiagram D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q existence geometry hRigid ℓ ρ

private def cmHarrisArithmeticCoefficientDiagram :
    CoefficientDiagram Rcoeff (CategoryTheory.Prod.fst _ ℕᵒᵖ ⋙ scaledBase) :=
  @CoefficientDiagram.ofRestriction Rcoeff _ _ _ (scaledSchemes)
    (fun a => cmScaledSchemeDiagram_etale D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q existence geometry hRigid ℓ ρ a)
    (scaledCoefficients)

local notation "diagram" => cmHarrisArithmeticCoefficientDiagram D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q ρ ℓ existence geometry hRigid

private theorem cmHarrisArithmeticCoefficientStageMap (Y : CMScaledLevel D ρ ℓ)
    {i j : ℕᵒᵖ} (t : i ⟶ j) : (diagram).stageMap (op Y) t = (systemAt Y.level).map t := by
  have : ∀ {i j : (CMScaledLevel D ρ ℓ)ᵒᵖ × ℕᵒᵖ} (a : i ⟶ j),
      Etale ((scaledSchemes).map a).unop := fun a =>
    cmScaledSchemeDiagram_etale D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q existence geometry hRigid ℓ ρ a
  let f := ((scaledSchemes).map ((𝟙 (op Y), t) : (op Y, i) ⟶ (op Y, j))).unop
  have hf : f = 𝟙 _ := congrArg Quiver.Hom.unop ((scaledBase).map_id (op Y))
  have he := cmHarrisTransportSheafMap_id_le D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q existence geometry hRigid ℓ ρ Y (leOfHom t.unop) f rfl hf
  let E := (systemAt Y.level).obj i
  change (diagramInverseImageId Rcoeff scaledBase (op Y)).inv.app E ≫
    (inverseImageIsoRestriction f Rcoeff).hom.app E ≫ _ = _
  rw [show (scaledCoefficients).map ((𝟙 (op Y), t) : (op Y, i) ⟶ (op Y, j)) =
      cmHarrisStageTransportMap D C preservation composition unitCoherence associativity comparison
        symmetry stability square universality dualityNaturality polarizationStability compatibility h htor
        q existence geometry hRigid ℓ ρ Y.level (leOfHom t.unop) f hf from he]
  have hId : (inverseImageIsoRestriction f Rcoeff).hom.app E ≫
      (EtalePullback.restrictionCongr Rcoeff hf).hom.app E ≫
        (EtalePullback.restrictionId (ModuleCat.{0} Rcoeff)).hom.app E =
      (diagramInverseImageId Rcoeff scaledBase (op Y)).hom.app E := by
    rw [← Category.assoc]
    exact diagramInverseImageIsoRestriction_id Rcoeff (scaledSchemes) (op Y, i) E
  rw [cmHarrisStageTransportMap, ← Category.assoc ((EtalePullback.restrictionCongr Rcoeff hf).hom.app _),
    ← Category.assoc ((inverseImageIsoRestriction f Rcoeff).hom.app E), hId, Iso.inv_hom_id_app_assoc]
  congr 1

private def cmHarrisArithmeticCoefficientStageIso (Y : CMScaledLevel D ρ ℓ) :
    (diagram).stageDiagram (op Y) ≅ systemAt Y.level :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro i j t
    simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
    exact cmHarrisArithmeticCoefficientStageMap D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality polarizationStability
      compatibility h htor q ρ ℓ existence geometry hRigid Y t)

local notation "stageIso" => cmHarrisArithmeticCoefficientStageIso D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q ρ ℓ existence geometry hRigid

variable {X Y : CMScaledLevel D ρ ℓ} (f : X ⟶ Y)

/-- The arithmetic scaled coefficient pullback of a fixed transporter commutes with the
coefficient transitions on the two levels. -/
def cmHarrisArithmeticTransporterNatTrans :
    (systemAt Y.level) ⋙ inverseImage ((schemes).map f.hom) Rcoeff ⟶ systemAt X.level :=
  Functor.whiskerRight (stageIso Y).inv (inverseImage ((schemes).map f.hom) Rcoeff) ≫
    (diagram).stagePullback f.op ≫ (stageIso X).hom

/-- Its components are the original scaled arithmetic coefficient maps. -/
theorem cmHarrisArithmeticTransporterNatTrans_app (k : ℕᵒᵖ) :
    (cmHarrisArithmeticTransporterNatTrans D C preservation composition unitCoherence associativity
      comparison symmetry stability square universality dualityNaturality polarizationStability
      compatibility h htor q ρ ℓ existence geometry hRigid f).app k =
    (cmHarrisScaledArithmeticGaloisCoefficientDiagram D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q ℓ ρ existence geometry hRigid).map
        (cmScaledGaloisArrow D ℓ ρ f (𝟙 k) 1) := by
  change (inverseImage ((schemes).map f.hom) Rcoeff).map (𝟙 _) ≫ _ ≫ 𝟙 _ = _
  simp only [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
  rfl

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
