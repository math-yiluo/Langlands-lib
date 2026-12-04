import Langlands.Shimura.PEL.HarrisTaylorCMLambdaNormalInvariants
import Langlands.Shimura.PEL.HarrisTaylorCMNormalTraceHecke

/-! # The trace on λ-adic cohomology for normal inclusions -/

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
open Langlands.Global AdelicFunctoriality Langlands.CategoryTheory.StagewiseTrace
open Langlands.LinearAlgebra (baseChange_nsmul baseChange_sum)
open Langlands.Shimura.SmallLevelGaloisTower
open Langlands.Shimura.LevelHecke Langlands.Shimura.CompactOpenLevel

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

variable (U V : SmallCMLevel D) (hVU : V.obj.subgroup ≤ U.obj.subgroup)
  [(V.obj.subgroup.subgroupOf U.obj.subgroup).Normal] [Fintype (SmallCMResidualGroup D U V)]
  (e : ℕ) (he : CMHarrisLatticeScaled D ρ p (smallCMInclusion D hVU) e)

local notation "Q" => SmallCMResidualGroup D U V
local notation "a" => ℓ ^ e
local notation "m" => Fintype.card Q
local notation "res" => stageConj degree (cmScaledInclusion D ρ p hVU e e he)
local notation "deck" => fun g : Q => stageConj degree (X := ⟨V, 0⟩) (Y := ⟨V, e⟩)
  (cmScaledNormalInverseArrow D ρ p U V hVU e he g.out)

local notation "geomTrace" => cmHarrisNormalStageTrace D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q p ρ existence geometry hRigid U V hVU e he degree
local notation "geomResTrace" => cmHarrisScaledStageConj_inclusion_comp_trace D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q p ρ existence geometry hRigid
  U V hVU e he degree
local notation "geomTraceRes" => cmHarrisNormalStageTrace_comp_inclusion D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q p ρ existence geometry hRigid
  U V hVU e he degree

/-- The trace for a normal inclusion, obtained from the geometric stage traces after extending
scalars and canceling the factors used in the inverse system. -/
def cmHarrisLambdaNormalTrace :
    ((Hlev).obj (op V)).V →ₗ[Λ] ((Hlev).obj (op U)).V :=
  (((a * (a * m) : ℕ) : Λ)⁻¹) •
    (limitTrace res (deck) (geomTrace) a (a * m) (geomResTrace) (geomTraceRes)).hom.baseChange Λ

local notation "normalLambdaTrace" => cmHarrisLambdaNormalTrace D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q p ρ existence geometry hRigid l degree U V hVU e he
local notation "pull" => ((Hlev).map (smallCMInclusion D hVU).op).hom.hom

private theorem levelRestriction_eq : pull = (ℓΛ ^ e)⁻¹ • (lim.map res).hom.hom.baseChange Λ := by
  simpa only [Nat.add_sub_cancel_left] using
    cmHarrisLambdaLevelCohomology_map_hom_hom D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q p ρ existence geometry hRigid l degree
      (smallCMInclusion D hVU) (cmScaledInclusion D ρ p hVU e e he) rfl

private theorem levelDeck_eq (g : Q) :
    ((Hlev).map (smallCMNormalInverseArrow D U V hVU g.out).op).hom.hom =
      (ℓΛ ^ e)⁻¹ • (lim.map ((deck) g)).hom.hom.baseChange Λ := by
  simpa only [Nat.sub_zero] using
    cmHarrisLambdaLevelCohomology_map_hom_hom D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q p ρ existence geometry hRigid l degree
      (smallCMNormalInverseArrow D U V hVU g.out)
      (cmScaledNormalInverseArrow D ρ p U V hVU e he g.out) rfl

/-- The geometric trace of a restriction is the covering degree times the original class. -/
theorem cmHarrisLambdaNormalTrace_comp_pullback :
    (normalLambdaTrace).comp (pull) = (m : Λ) • LinearMap.id := by
  have : CharZero Λ := charZero_of_injective_algebraMap (algebraMap K Λ).injective
  have : Nonempty Q := ⟨1⟩
  have hcard : (m : Λ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hpow : ℓΛ ^ e ≠ 0 := pow_ne_zero _ (harrisCoefficientPrime_ne_zero_completion p l)
  have hStage := lim_map_hom_comp_limitTrace res (deck) (geomTrace) a (a * m)
    (geomResTrace) (geomTraceRes)
  rw [cmHarrisLambdaNormalTrace, levelRestriction_eq D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q p ρ existence geometry hRigid l degree U V hVU e he,
    LinearMap.smul_comp, LinearMap.comp_smul,
    ← LinearMap.baseChange_comp, ← ModuleCat.hom_comp, hStage, ModuleCat.hom_nsmul, baseChange_nsmul,
    ModuleCat.hom_id, LinearMap.baseChange_id, ← Nat.cast_smul_eq_nsmul Λ]
  simp only [Nat.cast_mul, Nat.cast_pow, smul_smul]
  congr 1
  field_simp [hpow, hcard] <;> ring

/-- Pulling a geometric trace back to the normal cover gives exactly the sum of its
deck transformations. -/
theorem cmHarrisLambdaPullback_comp_normalTrace :
    (pull).comp (normalLambdaTrace) =
      ∑ g : Q, ((Hlev).map (smallCMNormalInverseArrow D U V hVU g.out).op).hom.hom := by
  have : CharZero Λ := charZero_of_injective_algebraMap (algebraMap K Λ).injective
  have : Nonempty Q := ⟨1⟩
  have hcard : (m : Λ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hpow : ℓΛ ^ e ≠ 0 := pow_ne_zero _ (harrisCoefficientPrime_ne_zero_completion p l)
  have hStage := limitTrace_comp_lim_map_hom res (deck) (geomTrace) a (a * m)
    (geomResTrace) (geomTraceRes)
  rw [cmHarrisLambdaNormalTrace, levelRestriction_eq D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q p ρ existence geometry hRigid l degree U V hVU e he,
    LinearMap.smul_comp, LinearMap.comp_smul,
    ← LinearMap.baseChange_comp, ← ModuleCat.hom_comp, hStage, ModuleCat.hom_nsmul, baseChange_nsmul,
    ModuleCat.hom_sum, baseChange_sum, ← Nat.cast_smul_eq_nsmul Λ]
  simp only [levelDeck_eq D C preservation composition unitCoherence associativity comparison
    symmetry stability square universality dualityNaturality polarizationStability compatibility
    h htor q p ρ existence geometry hRigid l degree U V hVU e he,
    Nat.cast_mul, Nat.cast_pow, smul_smul, ← Finset.smul_sum]
  congr 1
  field_simp [hpow, hcard] <;> ring

local notation "hHlev" => isLevelTrivial_cmHarrisLambdaLevelCohomology D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q p ρ existence geometry hRigid l degree

/-- The geometric normal trace is the level trace in the existing tower Hecke action. -/
theorem cmHarrisLambdaNormalTrace_eq_levelHeckeOperator (hfix : TowerFixedVectorComparison (Hlev)) :
    normalLambdaTrace = levelHeckeOperator (Hlev) (hHlev) hfix U V 1 := by
  refine eq_levelHeckeOperator_one_of_normalTrace D U V hVU _ _ hfix (normalLambdaTrace) (fun x => ?_)
  have h := cmHarrisLambdaPullback_comp_normalTrace D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q p ρ existence geometry hRigid l degree U V hVU e he
  simpa only [LinearMap.comp_apply, LinearMap.sum_apply] using LinearMap.congr_fun h x

variable {J : SmallCMLevel D} (b : V ⟶ J)

local notation "a_b" => smallCMArrowElement D b
local notation "J_b" => heckeLevel (inverseOpposite U.obj) (inverseOpposite J.obj) a_b
local notation "m_b" => (inverseOpposite V.obj).subgroup.relIndex (J_b).subgroup

/-- The geometric trace and pullback along a normal refinement give the double-coset
operator after division by the index of the refinement in the Hecke intersection. -/
theorem cmHarrisLambdaNormalTrace_comp_transporter
    (hfix : TowerFixedVectorComparison (Hlev))
    (hb : (inverseOpposite V.obj).subgroup ≤ (J_b).subgroup) :
    (m_b : Λ)⁻¹ • (normalLambdaTrace).comp ((Hlev).map b.op).hom.hom =
      levelHeckeOperator (Hlev) (hHlev) hfix U J a_b := by
  have : CharZero Λ := charZero_of_injective_algebraMap (algebraMap K Λ).injective
  have hm : (m_b : Λ) ≠ 0 := by
    apply Nat.cast_ne_zero.mpr
    rw [← card_heckeCosets_one (J_b) (inverseOpposite V.obj), Nat.card_eq_fintype_card]
    exact Fintype.card_ne_zero
  rw [cmHarrisLambdaNormalTrace_eq_levelHeckeOperator D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q p ρ existence geometry hRigid l degree U V hVU e he hfix,
    levelHeckeOperator_trace_comp_refinement (Hlev) (hHlev) hfix U b hb,
    ← Nat.cast_smul_eq_nsmul Λ, smul_smul]
  change ((m_b : Λ)⁻¹ * (m_b : Λ)) • levelHeckeOperator (Hlev) (hHlev) hfix U J a_b =
    levelHeckeOperator (Hlev) (hHlev) hfix U J a_b
  rw [inv_mul_cancel₀ hm, one_smul]

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
