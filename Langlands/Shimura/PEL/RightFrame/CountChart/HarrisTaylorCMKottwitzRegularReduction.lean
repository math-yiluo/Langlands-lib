import Langlands.Shimura.PEL.RightFrame.CountChart.HarrisTaylorCMKottwitzPowerTraceStatements
import Langlands.Shimura.PEL.RightFrame.CountChart.HarrisTaylorCMKottwitzRegularStatement
import Langlands.Shimura.PEL.HarrisTaylorCMKottwitzTraceIdentityInputs
import Langlands.Shimura.PEL.HarrisTaylorCMGoodReductionUnramifiedProof
import Langlands.Shimura.PEL.HarrisTaylorCMKottwitzCohomologyDegreeBoundProof
import Langlands.Shimura.PEL.HarrisTaylorCMKottwitzRegularVanishing

/-! # From the CM power traces to the virtual and regular identities

The power traces have their polynomial at the count embedding `θc` and
Frobenius at `vθ`. The passage to characteristic polynomials preserves
both indices, also for virtual multiplicity zero.
-/

noncomputable section

universe wS wR

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame.CountChart

open NumberField _root_.Algebra Langlands.AbelianScheme HarrisPolarizedWeilLevel
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open Langlands.Shimura.Coefficients Langlands.Geometry
open Langlands.Global AdelicFunctoriality
open Langlands.Shimura.CompactOpenLevel Langlands.Shimura.RestrictedLevelColimit
open Langlands.Shimura.SmallLevelGaloisTower
open Langlands.Shimura.IsotypicGaloisAction
open Langlands.Shimura.ContinuousIsotypicGaloisRepresentation
open Langlands.GaloisRepresentation (chosenClosureEmbedding HasEulerPolynomialAt)
open Langlands.Shimura.KottwitzUnramified (UnramifiedChart LocalPoints SqrtPrime)
open Langlands.Shimura.KottwitzDual (IsKottwitzFramePolynomial)

/-- The prime number of a finite place of `ℚ`. -/
private theorem primesEquiv_rationalPrimePlace (p : ℕ) [Fact p.Prime] :
    ((Rat.HeightOneSpectrum.primesEquiv (rationalPrimePlace p) : Nat.Primes) : ℕ) = p := by
  unfold rationalPrimePlace
  exact congrArg Subtype.val (Rat.HeightOneSpectrum.primesEquiv.apply_symm_apply _)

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
  {K : Type} [Field K] [NumberField K]
  {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)
  (existence : RelativeDualSchemeExistenceStatement.{0})
  (geometry : RelativeDualSchemeGeometryStatement.{0})
  (hRigid : ∀ U : SmallCMLevel D, CMGeometricCoarseRigidity D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    compatibility h htor U.obj)
  (U : SmallCMLevel D)

set_option hygiene false in
/-- Harris's CM-type section `Φ`. -/
local notation "Φ" => harrisCMSection E (algebraMap L F) τ₀

set_option hygiene false in
/-- The place `v` of `F` determined by `θ`, via `Φ τ₁ : F → ℂ`. -/
local notation "vθ" => (harrisPlace p₀ θ (Φ C.distinguished)).1

/-- The count power traces give the virtual characteristic rational function. -/
def CMHarrisKottwitzTraceIdentityReductionStatement : Prop :=
  CMHarrisKottwitzPowerTraceIdentityStatement.{wS, wR} D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q ρ existence geometry hRigid U →
  CMHarrisKottwitzTraceIdentityStatement.{wS, wR} D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q ρ existence geometry hRigid U

set_option maxHeartbeats 4000000 in
/-- Combine the power traces with good reduction and the cohomological degree bound. -/
theorem cmHarrisKottwitzTraceIdentity_of_powerTrace :
    CMHarrisKottwitzTraceIdentityReductionStatement.{wS, wR} D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q ρ existence geometry hRigid U := by
  classical
  intro htr
  have hunr := cmHarrisKottwitzGoodReductionUnramified.{wS, wR} D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q ρ existence geometry hRigid U
  have hdeg := cmHarrisKottwitzCohomologyDegreeBound.{wS, wR} D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q ρ existence geometry hRigid U
  intro hdiv hn hρ V _ _ πf hadm hirr
  obtain ⟨S₀, hS₀⟩ := hunr hdiv hn
  obtain ⟨a, S, haux, hchart⟩ := @htr hdiv hn hρ V _ _ πf hadm hirr
  let f : Global.FinitePlace ℚ → ℕ :=
    fun w => ((Rat.HeightOneSpectrum.primesEquiv w : Nat.Primes) : ℕ)
  refine ⟨a, S ∪ S₀.image f, ?_, ?_⟩
  · intro ℓ hS hR lam
    refine ⟨?_, fun i hi hfix => ?_⟩
    · obtain ⟨p, v, hpT, hℓ, P, hPm, hPdeg, hP0, hPv⟩ := @haux ℓ hS hR lam S₀
      obtain ⟨j, H, hFrob, hid⟩ := cmHarrisKottwitz_traceIdentity_atPlace D C preservation
        composition unitCoherence associativity comparison symmetry stability square
        universality dualityNaturality polarizationStability compatibility h htor q ρ
        existence geometry hRigid U ℓ lam πf v.1 a P hPm hP0
        (fun i => @hS₀ p hpT v ℓ hS hR lam hℓ i.val) hPv
      exact ⟨p, v, hℓ, j, H, P, hPm, hPdeg, hFrob, hid⟩
    · exact subsingleton_cmHarrisHeckeMultiplicity_of_level D C preservation composition
        unitCoherence associativity comparison symmetry stability square universality
        dualityNaturality polarizationStability compatibility h htor q ρ existence geometry
        hRigid U ℓ lam πf i hfix (@hdeg hdiv hn ℓ hS hR lam i hi)
  · intro p₀ hp₀ hp hunrF c hlevel πp hπp
    have hpS : p₀ ∉ S := fun hmem => hp (Finset.mem_union_left _ hmem)
    have hp₀S₀ : rationalPrimePlace p₀ ∉ S₀ := fun hmem =>
      hp (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨_, hmem, primesEquiv_rationalPrimePlace p₀⟩))
    obtain ⟨hsph, hpolys, hnonsph⟩ := @hchart p₀ hp₀ hpS hunrF c hlevel πp hπp
    refine ⟨hsph, ?_, ?_⟩
    · intro θ s P hP ℓ hS hR lam hℓ
      exact cmHarrisKottwitz_traceIdentity_atPlace D C preservation composition unitCoherence
        associativity comparison symmetry stability square universality dualityNaturality
        polarizationStability compatibility h htor q ρ existence geometry hRigid U ℓ lam πf
        vθ a P hP.monic_and_natDegree.1 hP.eval_zero_ne_zero
        (fun i => @hS₀ (rationalPrimePlace p₀) hp₀S₀ (harrisPlace p₀ θ (Φ C.distinguished))
          ℓ hS hR lam hℓ i.val)
        (@hpolys θ s P hP ℓ hS hR lam hℓ)
    · intro hns θ ℓ hS hR lam hℓ
      exact cmHarrisKottwitz_traceIdentity_atPlace D C preservation composition unitCoherence
        associativity comparison symmetry stability square universality dualityNaturality
        polarizationStability compatibility h htor q ρ existence geometry hRigid U ℓ lam πf
        vθ a 1 Polynomial.monic_one (by simp)
        (fun i => @hS₀ (rationalPrimePlace p₀) hp₀S₀ (harrisPlace p₀ θ (Φ C.distinguished))
          ℓ hS hR lam hℓ i.val)
        (@hnonsph hns θ ℓ hS hR lam hℓ)

/-- Regular vanishing is independent of the polynomial index. -/
theorem cmHarrisKottwitzRegularMiddleDegree_of_trace
    (htrace : CMHarrisKottwitzTraceIdentityStatement.{wS, wR} D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q ρ existence geometry hRigid U) :
    CMHarrisKottwitzRegularMiddleDegreeStatement.{wS, wR} D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q ρ existence geometry hRigid U :=
  cmHarrisKottwitzRegularMiddleDegree_of_traceIdentity D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q ρ existence geometry hRigid U htrace
    (cmHarrisKottwitzRegularVanishing D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q ρ existence geometry hRigid U)

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame.CountChart
