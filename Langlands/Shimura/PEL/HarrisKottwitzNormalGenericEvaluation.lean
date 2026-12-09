import Langlands.Shimura.PEL.HarrisKottwitzNormalGenericCoefficient
import Langlands.Shimura.Coefficients.EtaleTransportPairEvaluation

/-! # Evaluation of the generic normal Harris coefficient in étale frames -/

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
  [Module.Finite ℚ A]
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
set_option maxHeartbeats 900000

variable (U V : SmallCMLevel D) (hVU : V.obj.subgroup ≤ U.obj.subgroup)
  (e : ℕ) (he : CMHarrisLatticeScaled D ρ ℓ (smallCMInclusion D hVU) e)
  {s t : ℕ} (f : (⟨V, s⟩ : CMScaledLevel D ρ ℓ) ⟶ ⟨U, t⟩)

local notation "right" => (schemes).map f.hom
local notation "left" => (schemes).map (smallCMInclusion D hVU)
local notation "inc" => cmScaledInclusion D ρ ℓ hVU e e he
local notation "arith" => cmHarrisArithmeticTransporterNatTrans D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q ρ ℓ existence geometry hRigid f
local notation "datum" => cmHarrisTransportDatum D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q existence geometry hRigid ℓ ρ
local notation "forward" k:max => datum f (le_refl k) right rfl
local notation "backward" k:max => datum (inc) (le_refl k) left rfl
local notation "coeffLevel" B:max k:max => cmHarrisCoefficientLevel D ρ ℓ B m hm k
local notation "torsor" B:max k:max => cmNormalGeometricTorsor_of_dominantCriterion
  D C preservation composition unitCoherence associativity comparison symmetry stability
  square universality dualityNaturality polarizationStability compatibility h htor B
  (coeffLevel B k) (cmHarrisCoefficientLevel_le D ρ ℓ B m hm k) q existence geometry
  (hRigid B) DominantUnramifiedEtaleProof.dominantUnramifiedEtale
local notation "actionAt" B:max k:max => (cmHarrisCoefficientDiagram D ρ ℓ B m hm).action (op k)
local notation "coeff" => cmHarrisNormalLefschetzGenericCoefficient D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q ρ ℓ existence geometry hRigid
  U V hVU e he f
local notation "Const" => constantSheaf (Scheme.smallEtaleTopology ((schemes).obj V))
  (ModuleCat.{0} Rcoeff)

/-- On torsion the weighted normal coefficient is the scaled transporter followed by the
reduction of the lattice inclusion, multiplied by the weight of the reverse leg. -/
def cmHarrisNormalLefschetzTorsionCoefficient (k : ℕ) :
    (actionAt U k).V ⟶ (actionAt U k).V :=
  (m ^ e) • (cmHarrisTorsionTransport D ρ ℓ f (le_refl k) ≫
    cmHarrisTorsionInclusion D ρ ℓ hVU k)

/-- In a common frame for the two legs, the generic normal coefficient acts by the scaled
transporter on torsion followed by the reduction of the lattice inclusion, with weight `m ^ e`. -/
theorem cmHarrisNormalLefschetzGenericCoefficient_sectionEvaluation (k : ℕ)
    {Q : ((schemes).obj V).Etale}
    (b : EtaleTransportDatum.CompatibleFrame (forward k) (backward k) Q) :
    ((coeff (op k)).hom.app (op Q)) ≫
        inverseImageAssociatedSectionEvaluation left (torsor U k).val (actionAt U k)
          (b.reverseLift ≫ (backward k).toSource) =
      inverseImageAssociatedSectionEvaluation right (torsor U k).val (actionAt U k)
          (b.forwardLift ≫ (forward k).toSource) ≫
        ((Const).map (cmHarrisNormalLefschetzTorsionCoefficient D ρ ℓ U V hVU e f k)).hom.app
          (op Q) := by
  have := cmSchemeTower_map_inclusion_etale D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    dualityNaturality polarizationStability compatibility h htor q existence geometry hRigid
    hVU ℓ ρ
  have := cmSchemeTower_map_etale_of_dominantCriterion D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    dualityNaturality polarizationStability compatibility h htor existence geometry hRigid
    DominantUnramifiedEtaleProof.dominantUnramifiedEtale q f.hom
  have := cmScaledTransportLevel_normal D ℓ ρ (inc) k k
  let c := cmHarrisTorsionInclusionHom D ρ ℓ hVU k
    (cmScaledTransportLevel D ℓ ρ (inc) k k)
    (cmScaledTransportLevel_le_coeff D ℓ ρ (inc) k k)
    (cmScaledTransportLevel_conj D ℓ ρ (inc) k k)
  have hforward : (arith).app (op k) =
      (inverseImageIsoRestriction right Rcoeff).hom.app ((systemAt U).obj (op k)) ≫
        (forward k).sheafMap (torsor V k).property := by
    rw [cmHarrisArithmeticTransporterNatTrans_app]
    rfl
  unfold cmHarrisNormalLefschetzGenericCoefficient cmHarrisReverseSheafMap
  rw [hforward, Category.assoc]
  exact (forward k).weightedComposite_sectionEvaluation (backward k) (torsor U k).property
    (torsor V k).property c b (m ^ e)

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

