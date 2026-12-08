import Langlands.Cohomology.EtaleFiniteness.LocallyConstantValue
import Langlands.Cohomology.EtaleFiniteness.StalkReduction
import Langlands.Shimura.Coefficients.HarrisUniformizerValue
import Langlands.Shimura.PEL.HarrisKottwitzLambdaUniformizer
import Langlands.Shimura.PEL.HarrisKottwitzModelReductionTransitions
import Langlands.Shimura.PEL.HarrisTaylorCMCoefficientScalar

/-! # The lisse uniformizer reductions of the Harris coefficients -/

noncomputable section

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField _root_.Algebra _root_.AlgebraicGeometry _root_.CategoryTheory
open _root_.CategoryTheory.Limits Opposite
open Langlands.AbelianScheme HarrisPolarizedWeilLevel
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open Langlands.Shimura.Coefficients Langlands.Cohomology
open Langlands.Cohomology.PowerReductionRefinement
open Langlands.Geometry EtaleDerivedSections EtaleInverseImage EtaleCohomologyAction
open Langlands.Global AdelicFunctoriality Langlands.AlgebraicGeometry
open scoped Pointwise

set_option autoImplicit false
set_option hygiene false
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
  (q : CMRepresentabilityStatement D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor)
  (U : SmallCMLevel D)
  [Module.Finite ℚ A]
  {K : Type} [Field K] [NumberField K]
  {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)
  (p : Global.FinitePlace ℚ) (m : ℕ) (hm : m ≠ 0)
  (existence : RelativeDualSchemeExistenceStatement.{0})
  (geometry : RelativeDualSchemeGeometryStatement.{0})
  (hRigid : CMGeometricCoarseRigidity D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    compatibility h htor U.obj)

local notation "chosen" => chosenCMLevelRepresentation D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q
local notation "levelOver" => (representedCMOverTower D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor chosen).obj U
local notation "system" => cmHarrisCoefficientSystem D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q U ρ p m hm existence geometry hRigid
local notation "covers" => cmHarrisCoefficientEtaleDiagram D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q U ρ p m hm
  existence geometry hRigid
local notation "coversFinite" => cmHarrisCoefficientEtaleDiagram_isFiniteGeometricTorsor
  D C preservation composition unitCoherence associativity comparison symmetry stability
  square universality dualityNaturality polarizationStability compatibility h htor
  q U ρ p m hm existence geometry hRigid
local notation "Rcoeff" => HarrisCoefficientIntegers K p
local notation "ordinaryLevel" => CompactOpenLevel.inverseOpposite U.obj

/-- Every generic Harris coefficient stage takes the value of the full
Harris lattice reduction on its coefficient torsor. -/
theorem cmHarrisCoefficientSystem_locallyConstantValue (k : ℕ) :
    IsEtaleLocallyConstantWithValue ((system).obj (op k))
      (harrisTorsionAction ρ p ordinaryLevel m k).V :=
  isEtaleLocallyConstantWithValue_of_overPullbackIso
    ((covers).obj.obj (op k)) (coversFinite (op k)).2.2.1 _
    (cmHarrisCoefficientSystemTrivialization D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q U ρ p m hm existence geometry hRigid (op k))

/-- The generic Harris coefficient transitions satisfy the power-cokernel
condition for the rational integer defining the reductions. -/
theorem cmHarrisCoefficientSystem_powerCokernelSystem :
    IsPowerCokernelSystem (m : Rcoeff) system id := by
  intro i j hij
  let f : (op j : ℕᵒᵖ) ⟶ op i := (homOfLE hij).op
  let hc := cmHarrisCoefficientSystemScalarIsCokernel D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q U ρ p m hm existence geometry hRigid f
  refine ⟨_, ⟨CokernelCofork.isColimitOfIsColimitOfIff' hc
    ((m : Rcoeff) ^ i • 𝟙 ((system).obj (op j))) ?_⟩⟩
  intro Z g
  rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul]

variable {v : Global.FinitePlace F} (M : CMHarrisCoefficientModel v levelOver system)
variable (l : FinitePlacesAbove K p) {Z : Scheme.{0}} (f : Z ⟶ M.model.left)

local notation "O" => CoefficientIntegers l.1
local notation "ev" => Pi.evalRingHom (fun j : FinitePlacesAbove K p => CoefficientIntegers j.1) l

/-- The positive uniformizer-power reductions of the projected model
coefficients after inverse image. -/
def cmHarrisModelUniformizerReduction (π : O) : ℕᵒᵖ ⥤ ModuleSheaf Z O :=
  cmHarrisUniformizerReduction l π (M.coefficients ⋙ inverseImage f Rcoeff)

/-- Every uniformizer-power stage on the model, including its pullback to
the special fibre, is étale locally free over its coefficient quotient. -/
theorem cmHarrisModelUniformizerReduction_locallyFree {π : O} {e : ℕ}
    (hπ : Irreducible π) (he : 0 < e) (hassoc : Associated (m : O) (π ^ e)) (k : ℕ) :
    IsEtaleLocallyConstantWithValue
      ((cmHarrisModelUniformizerReduction D C preservation composition unitCoherence
        associativity comparison symmetry stability square universality dualityNaturality
        polarizationStability compatibility h htor q U ρ p m hm existence geometry hRigid M l f π).obj
          (op k))
      (ModuleCat.of O (Fin (Module.finrank K W) → O ⧸ (IsLocalRing.maximalIdeal O) ^ (k + 1))) := by
  let K' := op (k + 1)
  have hg := cmHarrisCoefficientSystem_locallyConstantValue D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q U ρ p m hm existence geometry hRigid (k + 1)
  have : Smooth M.model.hom := M.smooth
  have hDense := TraitModel.dense_range_of_isPullback M.genericPullback
  have hModel := (M.finiteLocallyConstant K').withValue_of_dense M.genericInclusion hDense
    (hg.ofIso (M.genericComparison.app K'))
  exact (((hModel.inverseImage f).extendScalars ev).scalarCokernel (π ^ (k + 1))).ofValueIso
    (harrisUniformizerStageValueIso ρ p ordinaryLevel l m (k + 1) hπ he hassoc)

/-- Successor transitions of the Harris uniformizer reductions are
surjective on geometric stalks, with kernel the preceding maximal-ideal power. -/
theorem cmHarrisModelUniformizerReduction_stalk {π : O} {e : ℕ}
    (hπ : Irreducible π) (he : 0 < e) (hassoc : Associated (m : O) (π ^ e))
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ Z) (k : ℕ) :
    let L' := cmHarrisModelUniformizerReduction D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q U ρ p m hm existence geometry hRigid M l f π
    let g := ((Scheme.pointSmallEtale x).sheafFiber.map (L'.map (homOfLE k.le_succ).op)).hom
    Function.Surjective g ∧ LinearMap.ker g = (IsLocalRing.maximalIdeal O ^ (k + 1)) • ⊤ := by
  have hD := cmHarrisCoefficientSystem_powerCokernelSystem D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q U ρ p m hm existence geometry hRigid
  have hQ := cmHarrisUniformizerPowerCokernel l he hassoc (M.powerCokernelSystem_inverseImage hD f)
  have hh : k + 1 ≤ k + 2 := Nat.le_succ _
  have hs := stalkTransition_surjective_ker (Scheme.pointSmallEtale x) hQ hh
  dsimp only [_root_.id] at hs
  rw [← (IsDiscreteValuationRing.irreducible_iff_uniformizer π).mp hπ] at hs
  exact hs

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
