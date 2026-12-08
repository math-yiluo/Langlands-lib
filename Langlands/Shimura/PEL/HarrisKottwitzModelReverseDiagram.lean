import Langlands.Shimura.PEL.HarrisKottwitzModelTransporterDiagram
import Langlands.Shimura.PEL.HarrisKottwitzModelReverse
import Langlands.Geometry.EtaleInverseImageLinear

/-! # Weighted reverse maps of the full Harris coefficient diagrams -/
noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option hygiene false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped TensorProduct

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField IsDedekindDomain _root_.Algebra Langlands.AbelianScheme HarrisPolarizedWeilLevel
open Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open Langlands.Shimura.Coefficients Langlands.Geometry Langlands.Global AdelicFunctoriality
open Langlands.Shimura.DecompositionGroupAction Langlands.GaloisRepresentation
open Langlands.Cohomology Langlands.Cohomology.EtaleSmoothProperInertia
open EtaleInverseImage EtaleDerivedSections EtaleDerivedGlobalPullback EtaleGeometricDiagram
open Langlands.Shimura.PEL.HarrisKottwitz
open Langlands.CategoryTheory.StagewiseTrace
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

local notation "chosen" => chosenCMLevelRepresentation D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q
local notation "levelOver" U:max => (representedCMOverTower D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor chosen).obj U
local notation "Xbar" U:max => (cmGeometricSchemeTower D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q).obj U

variable (v : Global.FinitePlace F)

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


variable (U V : SmallCMLevel D) (hVU : V.obj.subgroup ≤ U.obj.subgroup) (e : ℕ)
  (he : CMHarrisLatticeScaled D ρ ℓ (smallCMInclusion D hVU) e)
  (MU : CMHarrisCoefficientModel v (levelOver U) (systemAt U))
  (MV : CMHarrisCoefficientModel v (levelOver V) (systemAt V))
  (Ψ : MV.model.left ⟶ MU.model.left)
  (hΨg : MV.genericInclusion ≫ Ψ = (schemes).map (smallCMInclusion D hVU) ≫ MU.genericInclusion)

attribute [local instance] CMHarrisCoefficientModel.smooth

local notation "f" => cmScaledInclusion D ρ ℓ hVU e e he
local notation "ηmap" => (schemes).map (smallCMInclusion D hVU)
local notation "I" g:max => inverseImage g Rcoeff
local notation "sourceIso" => cmHarrisTransporterGenericSourceIso D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q v ρ ℓ existence geometry hRigid f MV MU Ψ hΨg
local notation "ηforward" => cmHarrisArithmeticTransporterNatTrans D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q ρ ℓ existence geometry hRigid f
local notation "forward" => cmHarrisModelTransporterCoefficientNatTrans D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q v ρ ℓ existence geometry hRigid f MV MU Ψ hΨg
local notation "reverseMap" => fun k => cmHarrisModelReverseMap D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q v ρ ℓ existence geometry hRigid U V hVU e he k MU MV Ψ hΨg
local notation "pGeneric" => cmHarrisCoefficientModel_traitPullback D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q v ρ ℓ existence geometry hRigid V MV

private def cmHarrisGenericInclusionReverseComponent (k : ℕᵒᵖ) :
    (systemAt V).obj k ⟶ (I ηmap).obj ((systemAt U).obj k) := by
  haveI := cmSchemeTower_map_inclusion_etale D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    dualityNaturality polarizationStability compatibility h htor q existence geometry hRigid hVU ℓ ρ
  exact cmHarrisReverseSheafMap D C preservation composition unitCoherence associativity comparison
    symmetry stability square universality dualityNaturality polarizationStability compatibility
    h htor q existence geometry hRigid ℓ ρ hVU e e he k.unop ηmap rfl ≫
    (inverseImageIsoRestriction ηmap Rcoeff).inv.app ((systemAt U).obj k)

local notation "ηreverse" => cmHarrisGenericInclusionReverseComponent D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q ρ ℓ existence geometry hRigid U V hVU e he

private theorem cmHarrisGenericInclusionForwardComponent_eq (k : ℕᵒᵖ) :
    letI := cmSchemeTower_map_inclusion_etale D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q existence geometry hRigid hVU ℓ ρ
    (ηforward).app k = (inverseImageIsoRestriction ηmap Rcoeff).hom.app ((systemAt U).obj k) ≫
      cmHarrisTransportSheafMap D C preservation composition unitCoherence associativity comparison
        symmetry stability square universality dualityNaturality polarizationStability compatibility
        h htor q existence geometry hRigid ℓ ρ f (le_refl k.unop) ηmap rfl := by
  rw [cmHarrisArithmeticTransporterNatTrans_app]
  rfl

private theorem cmHarrisGenericInclusionForwardReverse (k : ℕᵒᵖ) :
    (ηforward).app k ≫ ηreverse k = (m ^ e) • 𝟙 _ := by
  have := cmSchemeTower_map_inclusion_etale D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    dualityNaturality polarizationStability compatibility h htor q existence geometry hRigid hVU ℓ ρ
  rw [cmHarrisGenericInclusionForwardComponent_eq, cmHarrisGenericInclusionReverseComponent]
  simp only [Category.assoc]
  rw [← Category.assoc _ _ ((inverseImageIsoRestriction ηmap Rcoeff).inv.app ((systemAt U).obj k)),
    cmHarrisTransportSheafMap_reverse]
  let b := (inverseImageIsoRestriction ηmap Rcoeff).app ((systemAt U).obj k)
  change b.hom ≫ ((m ^ e) • 𝟙 _) ≫ b.inv = (m ^ e) • 𝟙 _
  simp only [Preadditive.nsmul_comp, Preadditive.comp_nsmul]
  exact congrArg ((m ^ e) • ·) ((congrArg (b.hom ≫ ·) (Category.id_comp b.inv)).trans b.hom_inv_id)

private theorem cmHarrisGenericInclusionReverseForward (k : ℕᵒᵖ) :
    ηreverse k ≫ (ηforward).app k = (m ^ e) • 𝟙 _ := by
  have := cmSchemeTower_map_inclusion_etale D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    dualityNaturality polarizationStability compatibility h htor q existence geometry hRigid hVU ℓ ρ
  rw [cmHarrisGenericInclusionForwardComponent_eq, cmHarrisGenericInclusionReverseComponent]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc]
  rw [cmHarrisReverseSheafMap_transport]

private theorem cmHarrisModelInclusionForward_restrict (k : ℕᵒᵖ) :
    (I MV.genericInclusion).map ((forward).app k) =
      (sourceIso).hom.app k ≫ (ηforward).app k ≫ MV.genericComparison.inv.app k :=
  inverseImage_finiteLocallyConstantNaturalExtension_app _ _ _ _ _ _ _

private theorem cmHarrisModelInclusionReverse_restrict (k : ℕᵒᵖ) :
    (I MV.genericInclusion).map (reverseMap k) =
      MV.genericComparison.hom.app k ≫ ηreverse k ≫ (sourceIso).inv.app k := by
  rw [inverseImage_cmHarrisModelReverseMap]
  simp [cmHarrisModelGenericReverse, modelGenericReverse, cmHarrisGenericInclusionReverseComponent,
    cmHarrisTransporterGenericSourceIso, Category.assoc]

/-- The forward and reverse model maps of an inclusion compose to the expected power
of the rational coefficient prime. -/
theorem cmHarrisModelInclusionForwardReverse (k : ℕᵒᵖ) :
    (forward).app k ≫ reverseMap k = (m ^ e) • 𝟙 _ := by
  apply (inverseImage_map_bijective_of_smoothTrait (levelOver V).hom MV.model.hom
    MV.genericInclusion pGeneric ((MU.finiteLocallyConstant k).inverseImage Ψ)).injective
  simp only [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_nsmul,
    CategoryTheory.Functor.map_id, cmHarrisModelInclusionForward_restrict,
    cmHarrisModelInclusionReverse_restrict, Category.assoc, Iso.inv_hom_id_app_assoc]
  rw [← Category.assoc ((ηforward).app k), cmHarrisGenericInclusionForwardReverse]
  simp

/-- The same scalar occurs in the other order. -/
theorem cmHarrisModelInclusionReverseForward (k : ℕᵒᵖ) :
    reverseMap k ≫ (forward).app k = (m ^ e) • 𝟙 _ := by
  apply (inverseImage_map_bijective_of_smoothTrait (levelOver V).hom MV.model.hom
    MV.genericInclusion pGeneric (MV.finiteLocallyConstant k)).injective
  simp only [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_nsmul,
    CategoryTheory.Functor.map_id, cmHarrisModelInclusionForward_restrict,
    cmHarrisModelInclusionReverse_restrict, Category.assoc, Iso.inv_hom_id_app_assoc]
  rw [← Category.assoc (ηreverse k), cmHarrisGenericInclusionReverseForward]
  simp

/-- The model reverse coefficients weighted by the inclusion's scaling factor
form a map of the full inverse systems. -/
def cmHarrisModelWeightedReverseNatTrans : MV.coefficients ⟶ MU.coefficients ⋙ I Ψ :=
  weightedReverseNatTrans forward reverseMap (m ^ e)
    (cmHarrisModelInclusionForwardReverse D C preservation composition unitCoherence associativity
      comparison symmetry stability square universality dualityNaturality polarizationStability compatibility
      h htor q v ρ ℓ existence geometry hRigid U V hVU e he MU MV Ψ hΨg)
    (cmHarrisModelInclusionReverseForward D C preservation composition unitCoherence associativity
      comparison symmetry stability square universality dualityNaturality polarizationStability compatibility
      h htor q v ρ ℓ existence geometry hRigid U V hVU e he MU MV Ψ hΨg)

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
