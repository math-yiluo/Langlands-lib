import Langlands.AlgebraicGeometry.Picard.DualAbelianBaseChangeProof
import Langlands.Geometry.EtaleFrobeniusCorrespondenceLefschetzProof
import Langlands.Global.PrimeToRationalProfiniteIntegerComparisonProof
import Langlands.Shimura.PEL.HarrisKottwitzGenericFibreProof
import Langlands.Shimura.PEL.HarrisKottwitzGoodPrimeLevel
import Langlands.Shimura.PEL.HarrisKottwitzHeckeSupport
import Langlands.Shimura.PEL.HarrisKottwitzIntegralModelAlmostAllPrimesProof
import Langlands.Shimura.PEL.HarrisKottwitzRegularLefschetzAtChart
import Langlands.Shimura.PEL.HarrisKottwitzRegularPointCountProof
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzRegularCountTestComparisonProof

/-! # The regular geometric side outside finitely many primes -/

noncomputable section

universe wS wR

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame

open NumberField
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.AlgebraicGeometry.Picard
open Langlands.Geometry.EtaleFrobeniusCorrespondenceLefschetz
open Langlands.Global
open Langlands.Scheme.Modules
open Langlands.Shimura.CentralSimpleUnitaryData
open Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
open Langlands.Shimura.CompactOpenLevel
open Langlands.Shimura.KottwitzGlobal Langlands.Shimura.KottwitzUnramified
open Langlands.Shimura.PEL.HarrisKottwitz Langlands.Shimura.PEL.KottwitzPointCount

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1500000
set_option maxRecDepth 1500

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
variable [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
variable [Algebra E F] [Algebra.IsQuadraticExtension E F]
variable [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
variable {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
variable {L : Type} [Field L] [NumberField L] [IsCMField L]
variable [Algebra.IsQuadraticExtension ℚ L] [Algebra L F] {τ₀ : L →+* ℂ}
variable (C : HarrisSignatureCharts D.toSecondKindInvolution n
  (harrisCMSection E (algebraMap L F) τ₀))
variable (preservation : pullbackTensorComparisonIsIsoStatement.{0})
variable (composition : PullbackTensorCompositionStatement.{0})
variable (unitCoherence : PullbackTensorUnitCoherenceStatement.{0})
variable (associativity : ExplicitPullbackTensorAssociativityStatement.{0})
variable (comparison : TensorMonoidalLeftUnitorComparisonStatement.{0})
variable (symmetry : PullbackTensorSymmetryStatement.{0})
variable (stability : PicardZeroPullbackStatement.{0})
variable (square : MumfordBundlePicardZeroStatement.{0})
variable (universality : PicardZeroUniversalBaseChangeStatement.{0})
variable (dualityNaturality : DualAbelianBaseChangeNaturalityStatement.{0})
variable (polarizationStability : PolarizationBaseChangeStatement.{0})
variable (compatibility : RelativeFiniteWeilTransitionStatement.{0})
variable (h : Global.RationalProfiniteIntegerAdeleComparison)
variable (htor : TorsionFiniteEtaleStatement.{0})
variable (q : CMRepresentabilityStatement D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor)
variable [Module.Finite ℚ A] {K : Type} [Field K] [NumberField K]
variable {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
variable (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)
variable (existence : RelativeDualSchemeExistenceStatement.{0})
variable (geometry : RelativeDualSchemeGeometryStatement.{0})
variable (hRigid : ∀ U : SmallCMLevel D, CMGeometricCoarseRigidity D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  compatibility h htor U.obj)
variable (U : SmallCMLevel D)

set_option hygiene false in
local notation "prereqs" => Prerequisites.mk preservation square universality stability composition
  unitCoherence associativity comparison symmetry dualAbelianBaseChange polarizationStability

/-- Localize the fixed Harris order and collect the finite exclusions needed for the
regular Lefschetz formula. The generic-fibre comparison is available at each resulting
hyperspecial chart. -/
theorem cmHarrisKottwitzRegularSupportLefschetzGeometricSide :
    CMHarrisKottwitzRegularSupportLefschetzGeometricSideStatement.{wS, wR} D C
      preservation composition unitCoherence associativity comparison symmetry stability
      square universality dualityNaturality polarizationStability compatibility h htor
      q ρ existence geometry hRigid U := by
  classical
  intro hdiv hn hρ q₀ hq₀ cq w s c hreg
  let : Algebra E (Adeles F) := Algebra.compHom (Adeles F) (algebraMap E F)
  let : IsScalarTower E F (Adeles F) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let : Algebra ℚ (Adeles E) := Algebra.compHom (Adeles E) (algebraMap ℚ E)
  obtain ⟨v, hv⟩ := U.property
  let e : Global.FinitePlace ℚ ≃ Nat.Primes := Rat.HeightOneSpectrum.primesEquiv
  obtain ⟨Sdatum, hSdatum⟩ :=
    exists_harrisOrderPrimeLocalDatum_at_splitLevels D C (inverseOpposite U.obj)
  obtain ⟨Ssupport, hSsupport⟩ :=
    exists_finiteLocalSupport D.rationalInvolution (inverseOpposite U.obj) s
  obtain ⟨Smodel, hSmodel⟩ := integralModelAlmostAllPrimes D C prereqs h compatibility U
  refine ⟨Sdatum ∪ (Ssupport ∪ (Smodel ∪ {q₀, (e v).1})), ?_⟩
  intro p hp hpOutside hunr chart Kaway hsplit θ j hj T B hMatch ℓ _ _ lam hℓ ι
  obtain ⟨hpDatum, hpSupport, hpModel, hpAux, hpSmall⟩ :
      p ∉ Sdatum ∧ p ∉ Ssupport ∧ p ∉ Smodel ∧ p ≠ q₀ ∧ p ≠ (e v).1 := by
    simpa only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] using hpOutside
  obtain ⟨Dat, Kp, hchart, hOrder⟩ := hSdatum p hpDatum chart Kaway hsplit
  have hAway := primeToRationalProfiniteIntegerAdeleComparisons h p
  obtain ⟨hRep, hEtale, hProper⟩ := hSmodel p hpModel hAway Dat Kp Kaway
    (by simpa only [hchart] using hsplit) hOrder
  have hGen := genericFibreComparison D C prereqs dualityNaturality compatibility hAway Dat Kp
  let vAway : PrimeToFinitePlace p := ⟨v, fun hmem => hpSmall (by
    rw [eq_rationalPrimePlace p hmem]
    exact congrArg Subtype.val (e.apply_symm_apply ⟨p, hp.out⟩).symm)⟩
  let ℓAway : PrimeToFinitePlace p := ⟨ℓ, fun hmem => hℓ (eq_rationalPrimePlace p hmem)⟩
  intro χ μreal _ m fInf hχ hm hReal
  exact cmHarrisTowerFixedHeckeGaloisTrace_regularGeometricSide_atChart.{wS, wR}
    (P := prereqs) dualityNaturality existence geometry q hRigid ρ Kp U ℓAway lam
    frobeniusCorrespondenceLefschetz.{0, 1, 1, 1}
    hRep hEtale hGen hProper (harrisKottwitzRegularPointCount D C prereqs compatibility h ρ)
    (regularCountTestComparison D C ρ)
    hdiv hn hρ hunr chart hchart vAway hv
    Kaway hsplit θ j hj hℓ ι s c (hSsupport p hpSupport) q₀ hpAux.symm cq w hreg
    μreal χ m fInf hχ hm hReal T B hMatch

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame
