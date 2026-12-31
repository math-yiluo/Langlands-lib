import Langlands.Shimura.PEL.RightFrame.CountChart.HarrisTaylorCMKottwitzRegularHeckeFrobeniusTrace
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzRegularLefschetzProof
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzTraceSidesReduction
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzMatsushimaTrace
import Langlands.Shimura.PEL.HarrisKottwitzIndexRealTestsProof
import Langlands.Shimura.PEL.HarrisComplexUniformizationProof
import Langlands.Shimura.PEL.HarrisRegularFormHasseKernel
import Langlands.Shimura.PEL.HarrisCMLambdaBettiNaturalityProof
import Langlands.Shimura.PEL.HarrisCMBettiTowerMatsushimaProof
import Langlands.Shimura.Unitary.KottwitzRegularSphericalFundamentalLemmaProof
import Langlands.Shimura.Unitary.KottwitzRegularSimilitudeFundamentalLemmaOfCoreProof
import Langlands.BaseChange.Unitary.SimilitudeRegularFundamentalLemmaProof
import Langlands.BaseChange.Unitary.SimilitudeRegularUnitFundamentalLemmaProof

/-! # From the regular Lefschetz comparison to local traces on the Harris CM tower -/

universe wS wR

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 3000

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame.CountChart

open NumberField _root_.Algebra Langlands.AbelianScheme HarrisPolarizedWeilLevel
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open Langlands.Shimura.Coefficients Langlands.Geometry
open Langlands.Global AdelicFunctoriality
open Langlands.GaloisRepresentation (padicAlgClComplexEquiv coefficientCompletionEmbedding)

open KottwitzLocal Langlands.BaseChange.Unitary in
private theorem regularMatching : RegularStableOrbitalMatchingOnAllStatement.{0, 0, 0, 0} :=
  regularSimilitudeSphericalFundamentalLemmaImpliesKottwitz
    (regularSimilitudeFundamentalLemmaOfCore.{0, 0, 0, 0}
      unramifiedSimilitudeRegularFundamentalLemma
      (fun F _ _ _ _ _ n _ =>
        unramifiedSimilitudeRegularUnitFundamentalLemma (F := F) (n := n))).1

/-- Transfer a trace identity when the same copy count multiplies the one-copy
alternating trace and each individual trace. -/
private theorem transferTrace {k : Type} [Field k] {ι : k →+* ℂ} {n d t t' : ℕ}
    {x : k} {y : Fin d → k} {z : Fin d → ℂ}
    (h : (n : ℂ) * ι x = (t : ℂ) * ∑ i : Fin d, (-1 : ℂ) ^ i.val * z i)
    (hc : t' = t) (hy : ∀ i, ι (y i) = (t' : ℂ) * z i) :
    (n : k) * x = ∑ i : Fin d, (-1 : k) ^ i.val * y i := by
  apply ι.injective
  rw [map_mul, map_natCast, h, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_pow, map_neg, map_one, hy i, hc, mul_left_comm]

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

/-- At any small level, the regular Hecke–Frobenius trace at `vθ` agrees after
multiplication by `n` with the tower Hecke trace for the conjugated count test. -/
theorem cmHarrisKottwitzRegularHeckeFrobeniusTrace :
    CMHarrisKottwitzRegularHeckeFrobeniusTraceStatement.{wS, wR} D C preservation
      composition unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q ρ existence geometry hRigid U := by
  cases n with
  | zero => exact (Nat.not_lt_zero 1 D.rank_gt_one).elim
  | succ r =>
    intro hdiv hn hρ q₀ _ cq w s c hreg
    obtain ⟨S, hS⟩ := RightFrame.cmHarrisKottwitzRegularSupportLefschetzAutomorphicTrace.{wS, wR}
      D C preservation composition unitCoherence associativity comparison symmetry stability
      square universality dualityNaturality polarizationStability compatibility h htor q ρ
      existence geometry hRigid U hdiv hn hρ q₀ cq w s c hreg
    refine ⟨S, ?_⟩
    intro p₀ _ hp hunr c' Kaway hsplit θ j hj T B ℓ _ _ lam hℓ
    have hmatch := regularMatching E F A D.toSecondKindInvolution (r + 1)
      (harrisCMSection E (algebraMap L F) τ₀) (isCMSection_harrisCMSection E (algebraMap L F) τ₀)
      C.hodgeFunction p₀ c' (by trivial) (θ.comp (starRingEnd ℂ)) j hj T B
    let ι : FiniteCompletion K lam.1 →+* ℂ :=
      (padicAlgClComplexEquiv _).toRingHom.comp (coefficientCompletionEmbedding lam.1)
    let : _root_.Algebra K ℂ := (ι.comp (algebraMap K (FiniteCompletion K lam.1))).toAlgebra
    have hirr : KottwitzReal.IsIrreducibleCoefficient D ρ :=
      ρ.isIrreducible_act_of_algebraicClosure hρ ℂ
    obtain ⟨χ, hχ, htests⟩ := KottwitzReal.harrisKottwitzIndexRealTests.{0, 0, 0, 0, 0}
      D C ρ hirr hn
    obtain ⟨μ, hμ⟩ := KottwitzReal.exists_isHaarMeasure_normOne D.rationalInvolution
    obtain ⟨_, f₂, -, hvalues, htrace⟩ := (htests μ hμ).2
    -- A singleton average uses the second index test with its own denominator n.
    have havg : KottwitzReal.packetAverage D (fun _ : Fin 1 => f₂) = f₂.toFun := by
      funext g
      simp [KottwitzReal.packetAverage]
    have heq := hS p₀ hp hunr c' Kaway hsplit θ j hj T B hmatch ℓ lam hℓ ι χ μ 1
      (fun _ => f₂) (r + 1) hχ Nat.one_pos (Nat.succ_pos r)
      (by
        rw [havg]
        exact fun γ hγ M =>
          (hvalues γ (KottwitzReal.IsRegularSemisimple.isSemisimple D C hγ) M).2)
      (by
        rw [havg]
        exact fun P hP => (htrace P hP).2.2.2)
    -- Use the period construction so that its index is the type of regular form classes.
    let u := cmHarrisComplexUniformizationOfInputs D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality compatibility h
      (Classical.choice complexExponentialStatement) complexPolarizationRiemann
      (harrisRealHodgeComparison D C) complexRiemann (harrisFormArithmetic D)
      dualityNaturality polarizationStability htor q
    have hcard : Nat.card u.index =
        Nat.card (Langlands.GroupScheme.NumberFieldHasseKernel ℚ D.rationalGroupScheme) :=
      D.card_harrisRegularFormClasses C hdiv
    have hnat := cmHarrisLambdaBettiNaturality.{wS, wR} D C ρ preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q existence geometry hRigid
    refine transferTrace heq hcard ?_
    intro i
    exact RightFrame.cmHarrisTowerFixedHeckeLocalTrace_eq_card_mul D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q ρ existence geometry hRigid U
      s c hsplit B.fj u hdiv hnat (cmHarrisBettiTowerMatsushima D C ρ) ℓ lam ι rfl i.val

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame.CountChart
