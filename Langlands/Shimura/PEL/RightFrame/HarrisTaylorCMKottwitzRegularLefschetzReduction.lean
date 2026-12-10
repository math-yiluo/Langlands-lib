import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzRegularLefschetz
import Langlands.Shimura.PEL.HarrisKottwitzRegularRealTests
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzCohomologyTraceProof

/-! # Reduction of the regular-support Lefschetz–automorphic trace identity

Central projection gives a test for the one-copy automorphic trace. The regular
geometric side can use this same test as a one-member family.
-/

noncomputable section

universe wS wR

set_option autoImplicit false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame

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
  (q : CMRepresentabilityStatement D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor)
  [Module.Finite ℚ A]
  {K : Type} [Field K] [NumberField K]
  {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)
  (existence : RelativeDualSchemeExistenceStatement.{0})
  (geometry : RelativeDualSchemeGeometryStatement.{0})
  (hRigid : ∀ U : SmallCMLevel D, CMGeometricCoarseRigidity D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    compatibility h htor U.obj)
  (U : SmallCMLevel D)

/-- The regular Lefschetz geometric side and central projection for each complex
coefficient structure imply the regular-support Lefschetz–automorphic trace identity.
This is the comparison of Kottwitz (1992), (5.2) and (5.3), using the one-copy
automorphic trace for a centrally covariant real test. -/
def CMHarrisKottwitzRegularSupportLefschetzTraceReductionStatement : Prop :=
  CMHarrisKottwitzRegularSupportLefschetzGeometricSideStatement.{wS, wR} D C preservation
      composition unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q ρ existence geometry hRigid U →
    (∀ _ : _root_.Algebra K ℂ, KottwitzReal.RegularCentreProjectionStatement D C ρ) →
    CMHarrisKottwitzRegularSupportLefschetzAutomorphicTraceStatement.{wS, wR} D C preservation
      composition unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q ρ existence geometry hRigid U

set_option backward.isDefEq.respectTransparency true in
set_option maxHeartbeats 300000 in
/-- Use the centrally projected real test in both trace formulas, with the original
finite Hecke test and the product Haar measure from the geometric side. -/
theorem cmHarrisKottwitzRegularSupportLefschetzTraceReduction :
    CMHarrisKottwitzRegularSupportLefschetzTraceReductionStatement.{wS, wR} D C preservation
      composition unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q ρ existence geometry hRigid U := by
  intro hGeometry hProjection
  unfold CMHarrisKottwitzRegularSupportLefschetzGeometricSideStatement at hGeometry
  intro hdiv hn hρ q₀ hq₀ cq w s c hRegular
  have hExceptional := @hGeometry hdiv hn hρ q₀ hq₀ cq w s c hRegular
  obtain ⟨S, hS⟩ := hExceptional
  refine ⟨S, ?_⟩
  intro p₀ hp₀ hp hunr c' Kaway hsplit θ j hj T B hB ℓ hDerived hModule lam hℓ ι
    χ μ₁ hHaar m fInf N hχ _hm hN hOrb hTrace
  let : _root_.Algebra K ℂ := (ι.comp (algebraMap K (FiniteCompletion K lam.1))).toAlgebra
  let f := KottwitzReal.averageTestFunction D.rationalInvolution fInf
  have hProjectionAt := hProjection (inferInstance : _root_.Algebra K ℂ)
  unfold KottwitzReal.RegularCentreProjectionStatement at hProjectionAt
  have hProjected := hProjectionAt χ hχ μ₁ hHaar f N hOrb hTrace
  obtain ⟨f', hCov, hOrb', hTrace'⟩ := hProjected
  let singleton : Fin 1 → KottwitzReal.TestFunction D.rationalInvolution χ := fun _ => f'
  have hAverage : KottwitzReal.packetAverage D singleton = f'.toFun := by
    funext g
    simp [KottwitzReal.packetAverage, singleton]
  have hGeometricSide :=
    @hS p₀ hp₀ hp hunr c' Kaway hsplit θ j hj T B hB ℓ hDerived hModule lam hℓ ι χ μ₁ hHaar
      1 singleton hχ Nat.one_pos (hAverage.symm ▸ hOrb')
  rw [hAverage] at hGeometricSide
  obtain ⟨μH, hProduct, Γ, hLefschetz⟩ := hGeometricSide
  have hOneCopy := cmHarrisKottwitzAutomorphicCohomologyTrace D C ρ U
  unfold CMHarrisKottwitzAutomorphicCohomologyTraceStatement at hOneCopy
  have hAutomorphic := @hOneCopy hdiv s c p₀ hp₀ c'.level Kaway hsplit B.fj
    (FiniteCompletion K lam.1) inferInstance inferInstance ι rfl χ μ₁ hHaar f' N hχ hN hCov
    hTrace' μH hProduct Γ
  let hasseCard : ℂ := Nat.card (Langlands.GroupScheme.NumberFieldHasseKernel ℚ D.rationalGroupScheme)
  calc
    _ = (N : ℂ) * (hasseCard * Γ.value) := congrArg ((N : ℂ) * ·) hLefschetz
    _ = hasseCard * ((N : ℂ) * Γ.value) := mul_left_comm _ _ _
    _ = _ := congrArg (hasseCard * ·) hAutomorphic.symm

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame
