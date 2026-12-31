import Langlands.Shimura.PEL.RightFrame.CountChart.HarrisTaylorCMKottwitzHeckeFrobeniusTraceStatement
import Langlands.Shimura.PEL.RightFrame.CountChart.HarrisTaylorCMKottwitzRegularHeckeFrobeniusTraceProof
import Langlands.Shimura.PEL.RightFrame.CountChart.HarrisTaylorCMHeckeOperatorSpanProof
import Langlands.Shimura.PEL.RightFrame.CountChart.RegularCellRefinement
import Langlands.Shimura.PEL.HarrisTaylorCMLambdaAdmissibleProof

/-! # Arbitrary finite Hecke tests on the normalized CM tower -/

noncomputable section

universe wS wR

open CategoryTheory AlgebraicGeometry

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 3000

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame.CountChart

open NumberField _root_.Algebra Langlands.AbelianScheme HarrisPolarizedWeilLevel
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open Langlands.Shimura.Coefficients Langlands.Geometry
open Langlands.Global AdelicFunctoriality
open Langlands.GaloisRepresentation (chosenClosureEmbedding padicAlgClComplexEquiv
  coefficientCompletionEmbedding geometricFrobeniusLift)
open Langlands.Shimura.DecompositionGroupAction (localRestriction)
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

variable (q : CMRepresentabilityStatement D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor)

variable [Module.Finite ℚ A]
  {K : Type} [Field K] [NumberField K]
  {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)
  (existence : RelativeDualSchemeExistenceStatement.{0})
  (geometry : RelativeDualSchemeGeometryStatement.{0})
  (hRigid : ∀ U : SmallCMLevel D, CMGeometricCoarseRigidity D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    compatibility h htor U.obj)
  (U : SmallCMLevel D)

/-- Recover the comparison at the original level using traces on regular cells of
one refinement. The exceptional set is fixed before choosing any comparison data. -/
theorem cmHarrisKottwitzHeckeFrobeniusTrace :
    CMHarrisKottwitzHeckeFrobeniusTraceStatement.{wS, wR} D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q ρ existence geometry hRigid U := by
  classical
  intro hdiv hn hρ s c
  obtain ⟨q₀, hq₀, cq, w, U', X, b, hreg, desc⟩ := exists_regularCellRefinement D L U s
  let N := 2 * (n - 1) + 1
  obtain ⟨t, ht⟩ := cmHarrisHeckeOperatorSpan.{wS, wR} D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    dualityNaturality polarizationStability compatibility h htor q ρ existence geometry hRigid U'
    hdiv N b
  choose S hS using fun x : X => cmHarrisKottwitzRegularHeckeFrobeniusTrace.{wS, wR}
    D C preservation composition unitCoherence associativity comparison symmetry stability square
    universality dualityNaturality polarizationStability compatibility h htor q ρ existence geometry
    hRigid U' hdiv hn hρ q₀ cq w {b x} (fun _ => (1 : K)) (hreg x)
  refine ⟨insert q₀ (t.biUnion S), ?_⟩
  intro p₀ _ hp hunr c' Kaway hsplit θ j hj T B ℓ _ _ lam hℓ
  have hpq : p₀ ≠ q₀ := fun h => hp (Finset.mem_insert.mpr (.inl h))
  obtain ⟨Kaway', hs', hdesc⟩ := desc p₀ hpq c' Kaway hsplit
  let Rlam := FiniteCompletion K lam.1
  let : CharZero Rlam := charZero_of_injective_algebraMap (algebraMap K Rlam).injective
  let ι : Rlam →+* ℂ :=
    (padicAlgClComplexEquiv _).toRingHom.comp (coefficientCompletionEmbedding lam.1)
  let : Algebra Rlam ℂ := ι.toAlgebra
  let Y (i : Fin N) := cmHarrisLambdaTowerExtendScalars D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q ℓ ρ existence geometry hRigid lam i.val Rlam
  have hY (i : Fin N) : (Y i).V.IsAdmissible :=
    HeckeFactorization.isAdmissible_extendScalars (k := Rlam)
      (cmHarrisLambdaTowerAdmissibleContinuous D C preservation composition unitCoherence
        associativity comparison symmetry stability square universality dualityNaturality
        polarizationStability compatibility h htor q ℓ ρ existence geometry hRigid lam i.val hdiv).2.1
  let v := (harrisPlace p₀ θ (harrisCMSection E (algebraMap L F) τ₀ C.distinguished)).1
  let γ := localRestriction v (chosenClosureEmbedding (NumberField.FinitePlace.embedding (K := F) v))
    (geometricFrobeniusLift v) ^ j
  have hfin (y : X) (hy : y ∈ t) : cellAlternatingTrace hs' B.fj γ n Y (b y) = 0 := by
    have hp' : p₀ ∉ S y := fun hm => hp (Finset.mem_insert_of_mem
      (Finset.mem_biUnion.mpr ⟨y, hy, hm⟩))
    have htr := hS y p₀ hp' hunr c' Kaway' hs' θ j hj T B ℓ lam hℓ
    have he := cellAlternatingTrace_combination hs' B.fj γ n Y {b y} (fun _ => (1 : K))
    rw [Finset.sum_singleton, map_one, one_mul] at he
    exact he.symm.trans (sub_eq_zero.mpr htr)
  have hall (x : X) : cellAlternatingTrace hs' B.fj γ n Y (b x) = 0 := by
    obtain ⟨a, ha⟩ := ht x
    exact cellAlternatingTrace_of_span hs' B.fj γ n Y b t x (fun y => algebraMap K Rlam (a y))
      (ha ℓ lam) hfin
  have hz := hdesc B.fj γ Y hY hall
  apply sub_eq_zero.mp
  exact (cellAlternatingTrace_combination hsplit B.fj γ n Y s c).trans
    (Finset.sum_eq_zero fun g hg => by rw [hz g hg, mul_zero])

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame.CountChart
