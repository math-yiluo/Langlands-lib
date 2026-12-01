import Langlands.Shimura.PEL.HarrisTaylorCMNormalStageTrace
import Langlands.Shimura.PEL.HarrisTaylorCMLambdaNormalInvariantsStatement
import Langlands.LinearAlgebra.TraceRangeInvariants
import Langlands.CategoryTheory.StagewiseTrace

/-! # Normal-level invariants of the CM `λ`-adic level cohomology -/

noncomputable section

universe wS wR

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField _root_.Algebra Langlands.AbelianScheme HarrisPolarizedWeilLevel
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open Langlands.Shimura.Coefficients Langlands.Geometry
open Langlands.Global AdelicFunctoriality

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

open Langlands.AlgebraicGeometry

variable (q : CMRepresentabilityStatement D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor)

local notation "Galois" => (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)
local notation "schemes" => cmSchemeTower D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q
local notation "geometricSchemes" => cmGeometricSchemeTower D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q
local notation "galoisMap" => cmGeometricGaloisMap D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q

variable [Module.Finite ℚ A]
  {K : Type} [Field K] [NumberField K] (p : Global.FinitePlace ℚ)
  {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)

local notation "Rcoeff" => HarrisCoefficientIntegers K p

variable (existence : RelativeDualSchemeExistenceStatement.{0})
  (geometry : RelativeDualSchemeGeometryStatement.{0})
  (hRigid : ∀ U : SmallCMLevel D, CMGeometricCoarseRigidity D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    compatibility h htor U.obj)

local notation "ℓ" => harrisCoefficientPrime p
local notation "hℓ" => harrisCoefficientPrime_ne_zero p

variable [∀ U : SmallCMLevel D, HasDerivedCategory.{wS}
    (EtaleDerivedSections.ModuleSheaf ((cmGeometricSchemeTower D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q).obj U)
        (HarrisCoefficientIntegers K p))]
  [HasDerivedCategory.{wR} (ModuleCat.{0} (HarrisCoefficientIntegers K p))]

variable (l : FinitePlacesAbove K p) (degree : ℕ)

attribute [local instance] harrisCoefficientComponentAlgebra

local notation "Λ" => FiniteCompletion K l.1
local notation "ℓΛ" => ((harrisCoefficientPrime p : ℕ) : FiniteCompletion K l.1)
local notation "Hlev" => cmHarrisLambdaLevelCohomology D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q p ρ existence geometry hRigid
  l degree
local notation "fixedCohomologyAction" U:max => cmHarrisGeometricGaloisCohomologyAction D C
  preservation composition unitCoherence associativity comparison symmetry stability square
  universality dualityNaturality polarizationStability compatibility h htor q U ρ p ℓ hℓ
  existence geometry (hRigid U)
local notation "stageConj" => cmHarrisScaledStageConj D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q p ρ existence geometry hRigid
local notation "raiseCmp" => cmHarrisScaledLambdaComparison_raise D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q p ρ existence geometry hRigid
  l degree
local notation "shiftCmp" => cmHarrisScaledLambdaComparison_shift D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q p ρ existence geometry hRigid
  l degree

/-- The map of a transporter `b : V ⟶ U` on the `λ`-adic level cohomology, computed with any
morphism `g : ⟨V, n⟩ ⟶ ⟨U, n'⟩` of scaled levels with transporter `b`: the extension of scalars
of the limit of the stagewise maps of `g`, divided by `ℓ ^ (n' - n)`. -/
theorem cmHarrisLambdaLevelCohomology_map_hom_hom {V U : SmallCMLevel D} (b : V ⟶ U)
    {n n' : ℕ} (g : (⟨V, n⟩ : CMScaledLevel D ρ p) ⟶ ⟨U, n'⟩)
    (hg : CMScaledLevel.Hom.hom g = b) :
    ((Hlev).map b.op).hom.hom =
      (ℓΛ ^ (n' - n))⁻¹ • (lim.map (stageConj degree g)).hom.hom.baseChange Λ := by
  rw [cmHarrisLambdaLevelCohomology_map, cmScaledDescentMap_eq D ρ p
    (harrisCoefficientPrime_ne_zero_completion p l) (raiseCmp) (shiftCmp) b g hg,
    cmScaledTransport_cmHarrisScaledLambdaComparison, ← cmHarrisScaledStageConj_eq,
    Action.smul_hom, ModuleCat.hom_smul,
    LatticeGaloisRepresentation.baseChangeActionFunctor_map_hom]

omit [IsCMField F] [IsScalarTower E F A] [IsScalarTower ℚ F A] [Module.Finite ℚ A] in
/-- The inverse right translation by `g ∈ U` on `U` is the level arrow of the element `g⁻¹ ∈ U`. -/
theorem smallCMSelfInverseArrow_eq_restrictedSelfArrow (U : SmallCMLevel D)
    (g : U.obj.subgroup) :
    smallCMSelfInverseArrow D U g =
      CompactOpenLevel.restrictedSelfArrow _ U _ (smallCMSelfInverseArrow_mem D U g) := by
  apply ObjectProperty.hom_ext
  apply Langlands.Shimura.CompactOpenLevel.Arrow.ext
  rfl

local notation "normalStageTrace" => cmHarrisNormalStageTrace D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q p ρ existence geometry hRigid

/-- For a normal inclusion `V ≤ U` of small CM levels with finite quotient `U / V` and an
admissible exponent `e` of the inclusion, the map of the inclusion on the `λ`-adic level
cohomology is injective with image the classes fixed by the inverse right translations by all
`g ∈ U`. -/
theorem cmHarrisLambdaLevelCohomology_normal_invariants (U V : SmallCMLevel D)
    (hVU : V.obj.subgroup ≤ U.obj.subgroup) [(V.obj.subgroup.subgroupOf U.obj.subgroup).Normal]
    [Fintype (SmallCMResidualGroup D U V)] (e : ℕ)
    (he : CMHarrisLatticeScaled D ρ p (smallCMInclusion D hVU) e) :
    Function.Injective ((Hlev).map (smallCMInclusion D hVU).op).hom.hom ∧
    Set.range ((Hlev).map (smallCMInclusion D hVU).op).hom.hom =
      {y | ∀ g : U.obj.subgroup,
        ((Hlev).map (smallCMNormalInverseArrow D U V hVU g).op).hom.hom y = y} := by
  have : CharZero Λ := charZero_of_injective_algebraMap (algebraMap K Λ).injective
  have : Nonempty (SmallCMResidualGroup D U V) := ⟨1⟩
  have hℓΛ := harrisCoefficientPrime_ne_zero_completion p l
  have hcard : Fintype.card (SmallCMResidualGroup D U V) ≠ 0 := Fintype.card_ne_zero
  have hℓe : ℓ ^ e ≠ 0 := pow_ne_zero _ hℓ
  refine Langlands.LinearAlgebra.injective_and_range_eq_fixed_of_baseChange
    (lim.map (stageConj degree (cmScaledInclusion D ρ p hVU e e he))).hom
    (Langlands.CategoryTheory.StagewiseTrace.limitTrace
      (stageConj degree (cmScaledInclusion D ρ p hVU e e he))
      (fun γ : SmallCMResidualGroup D U V =>
        stageConj degree (X := ⟨V, 0⟩) (Y := ⟨V, e⟩)
          (cmScaledNormalInverseArrow D ρ p U V hVU e he γ.out))
      (normalStageTrace U V hVU e he degree) (ℓ ^ e)
      (ℓ ^ e * Fintype.card (SmallCMResidualGroup D U V))
      (cmHarrisScaledStageConj_inclusion_comp_trace D C preservation composition unitCoherence
        associativity comparison symmetry stability square universality dualityNaturality
        polarizationStability compatibility h htor q p ρ existence geometry hRigid U V hVU e he
        degree)
      (cmHarrisNormalStageTrace_comp_inclusion D C preservation composition unitCoherence
        associativity comparison symmetry stability square universality dualityNaturality
        polarizationStability compatibility h htor q p ρ existence geometry hRigid U V hVU e he
        degree))
    (fun g : U.obj.subgroup =>
      (lim.map (stageConj degree (X := ⟨V, 0⟩) (Y := ⟨V, e⟩)
        (cmScaledNormalInverseArrow D ρ p U V hVU e he g))).hom)
    (fun γ : SmallCMResidualGroup D U V => γ.out)
    (ℓ ^ e * (ℓ ^ e * Fintype.card (SmallCMResidualGroup D U V)) *
      (ℓ ^ e * Fintype.card (SmallCMResidualGroup D U V)))
    ((ℓ ^ e * Fintype.card (SmallCMResidualGroup D U V)) * ℓ ^ e)
    (mul_ne_zero (mul_ne_zero hℓe (mul_ne_zero hℓe hcard)) (mul_ne_zero hℓe hcard))
    (mul_ne_zero (mul_ne_zero hℓe hcard) hℓe)
    (Langlands.CategoryTheory.StagewiseTrace.lim_map_hom_comp_limitTrace _ _ _ _ _ _ _)
    (Langlands.CategoryTheory.StagewiseTrace.limitTrace_comp_lim_map_hom _ _ _ _ _ _ _)
    ((Hlev).map (smallCMInclusion D hVU).op).hom.hom
    (fun g : U.obj.subgroup => ((Hlev).map (smallCMNormalInverseArrow D U V hVU g).op).hom.hom)
    (ℓΛ ^ (e + e - e))⁻¹ (ℓΛ ^ (e - 0))⁻¹ (inv_ne_zero (pow_ne_zero _ hℓΛ))
    (inv_ne_zero (pow_ne_zero _ hℓΛ))
    (cmHarrisLambdaLevelCohomology_map_hom_hom D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q p ρ existence geometry hRigid l degree
      (smallCMInclusion D hVU) (cmScaledInclusion D ρ p hVU e e he) rfl)
    (fun g => cmHarrisLambdaLevelCohomology_map_hom_hom D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q p ρ existence geometry
      hRigid l degree (smallCMNormalInverseArrow D U V hVU g)
      (cmScaledNormalInverseArrow D ρ p U V hVU e he g) rfl) ?_
  intro g
  rw [← ModuleCat.hom_comp, ← Action.comp_hom, ← Functor.map_comp, ← op_comp,
    smallCMNormalInverseArrow_comp_inclusion, op_comp, Functor.map_comp,
    smallCMSelfInverseArrow_eq_restrictedSelfArrow,
    isLevelTrivial_cmHarrisLambdaLevelCohomology D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q p ρ existence geometry hRigid l degree U _
      (smallCMSelfInverseArrow_mem D U g), Category.id_comp]

/-- Finite-level Galois descent for the `λ`-adic level cohomology (Harris–Taylor 2001, III.2,
p. 96). -/
theorem cmHarrisLambdaNormalInvariants :
    CMHarrisLambdaNormalInvariantsStatement D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q p ρ existence geometry hRigid l degree := by
  intro U V hVU _
  have : Finite (SmallCMResidualGroup D U V) := smallCMResidualGroup_finite D U V
  have := Fintype.ofFinite (SmallCMResidualGroup D U V)
  exact cmHarrisLambdaLevelCohomology_normal_invariants D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    dualityNaturality polarizationStability compatibility h htor q p ρ existence geometry hRigid
    l degree U V hVU (cmHarrisLatticeExponent D ρ p (smallCMInclusion D hVU))
    (cmHarrisLatticeScaled_exponent D ρ p _)

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
