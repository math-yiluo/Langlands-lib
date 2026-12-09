import Langlands.Shimura.PEL.HarrisKottwitzNormalFixedPointRestriction

/-! # The generic coefficient of the normal Harris correspondence -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField IsDedekindDomain IsLocalRing _root_.Algebra Langlands.AbelianScheme
open HarrisPolarizedWeilLevel
open Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open Langlands.Shimura.Coefficients Langlands.Geometry Langlands.Global AdelicFunctoriality
open EtaleInverseImage EtaleGeometricDiagram
open Langlands.Shimura.PEL.HarrisKottwitz

set_option autoImplicit false
set_option hygiene false
set_option quotPrecheck false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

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
  (q : CMRepresentabilityStatement D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor)
  (v : Global.FinitePlace F) [Module.Finite ℚ A]
  {K : Type} [Field K] [NumberField K]
  {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)
  (ℓ : Global.FinitePlace ℚ)
  (existence : RelativeDualSchemeExistenceStatement.{0})
  (geometry : RelativeDualSchemeGeometryStatement.{0})
  (hRigid : ∀ U : SmallCMLevel D, CMGeometricCoarseRigidity D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    compatibility h htor U.obj)

local notation "chosen" => chosenCMLevelRepresentation D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q
local notation "levelOver" U:max => (representedCMOverTower D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor chosen).obj U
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


set_option maxHeartbeats 900000

variable (U V : SmallCMLevel D) (hVU : V.obj.subgroup ≤ U.obj.subgroup)
  (e : ℕ) (he : CMHarrisLatticeScaled D ρ ℓ (smallCMInclusion D hVU) e)
  {s t : ℕ} (f : (⟨V, s⟩ : CMScaledLevel D ρ ℓ) ⟶ ⟨U, t⟩)

local notation "I" a:max => inverseImage a Rcoeff
local notation "right" => (schemes).map f.hom
local notation "left" => (schemes).map (smallCMInclusion D hVU)
local notation "inc" => cmScaledInclusion D ρ ℓ hVU e e he
local notation "arith" => cmHarrisArithmeticTransporterNatTrans D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q ρ ℓ existence geometry hRigid f

local notation "reverse" => cmHarrisReverseSheafMap D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q existence geometry hRigid ℓ ρ
  hVU e e he

/-- The generic coefficient for the normal correspondence at one torsion stage. It is the
scaled transporter followed by the reverse of the forgetting leg with its natural weight. -/
def cmHarrisNormalLefschetzGenericCoefficient (k : ℕᵒᵖ) :
    (I right).obj ((systemAt U).obj k) ⟶ (I left).obj ((systemAt U).obj k) :=
  haveI := cmSchemeTower_map_inclusion_etale D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    dualityNaturality polarizationStability compatibility h htor q existence geometry hRigid
    hVU ℓ ρ
  (arith).app k ≫ ((m ^ e) •
    (reverse k.unop left rfl ≫ (inverseImageIsoRestriction left Rcoeff).inv.app
      ((systemAt U).obj k)))

variable (MU : CMHarrisCoefficientModel v (levelOver U) (systemAt U))
  (MV : CMHarrisCoefficientModel v (levelOver V) (systemAt V))
  (Ψ Φ : MV.model.left ⟶ MU.model.left)
  (hΨg : MV.genericInclusion ≫ Ψ = left ≫ MU.genericInclusion)
  (hΦg : MV.genericInclusion ≫ Φ = right ≫ MU.genericInclusion)

attribute [local instance] CMHarrisCoefficientModel.smooth

local notation "compare" a:arg M:arg ha:arg => cmHarrisTransporterGenericSourceIso D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q v ρ ℓ existence geometry hRigid
  a MV MU M ha
local notation "modelForward" => cmHarrisModelTransporterCoefficientNatTrans D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q v ρ ℓ existence geometry hRigid
  f MV MU Φ hΦg
local notation "modelReverse" => cmHarrisModelReverseMap D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q v ρ ℓ existence geometry hRigid U V hVU e he
local notation "modelCoefficient" => cmHarrisNormalLefschetzModelCoefficient D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q v ρ ℓ existence geometry hRigid
  U V hVU e he MU MV Ψ hΨg f Φ hΦg

/-- Restricting the normal model coefficient to the generic fibre gives the generic weighted
composite under the comparisons of the two leg pullbacks. -/
theorem cmHarrisNormalLefschetzModelCoefficient_generic (k : ℕᵒᵖ) :
    (I MV.genericInclusion).map ((modelCoefficient).app k) =
      (compare f Φ hΦg).hom.app k ≫
        cmHarrisNormalLefschetzGenericCoefficient D C preservation composition unitCoherence
          associativity comparison symmetry stability square universality dualityNaturality
          polarizationStability compatibility h htor q ρ ℓ existence geometry hRigid U V hVU
          e he f k ≫
        (compare (inc) Ψ hΨg).inv.app k := by
  have := cmSchemeTower_map_inclusion_etale D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    dualityNaturality polarizationStability compatibility h htor q existence geometry hRigid
    hVU ℓ ρ
  let r := (reverse k.unop left rfl) ≫ (inverseImageIsoRestriction left Rcoeff).inv.app
    ((systemAt U).obj k)
  have hforward : (I MV.genericInclusion).map ((modelForward).app k) =
      (compare f Φ hΦg).hom.app k ≫ (arith).app k ≫ MV.genericComparison.inv.app k :=
    inverseImage_finiteLocallyConstantNaturalExtension_app _ _ _ _ _ _ _
  have hreverse : (I MV.genericInclusion).map (modelReverse k MU MV Ψ hΨg) =
      MV.genericComparison.hom.app k ≫ r ≫ (compare (inc) Ψ hΨg).inv.app k := by
    rw [inverseImage_cmHarrisModelReverseMap]
    simp [cmHarrisModelGenericReverse, modelGenericReverse, r,
      cmHarrisTransporterGenericSourceIso, Category.assoc]
  change (I MV.genericInclusion).map
    ((modelForward).app k ≫ ((m ^ e) • modelReverse k MU MV Ψ hΨg)) = _
  rw [Functor.map_comp, Functor.map_nsmul, hforward, hreverse]
  change _ = (compare f Φ hΦg).hom.app k ≫ ((arith).app k ≫ ((m ^ e) • r)) ≫
    (compare (inc) Ψ hΨg).inv.app k
  simp only [Preadditive.nsmul_comp, Preadditive.comp_nsmul, Category.assoc,
    Iso.inv_hom_id_app_assoc]

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
