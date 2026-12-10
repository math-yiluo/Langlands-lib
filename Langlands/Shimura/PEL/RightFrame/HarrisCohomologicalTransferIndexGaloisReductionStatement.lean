import Langlands.Shimura.PEL.RightFrame.HarrisCohomologicalTransferGaloisReductionStatement
import Langlands.Shimura.PEL.HarrisKottwitzIndexRealTests

/-! # The Galois representation of a cohomological transfer from the real index tests -/

universe wS wR uV

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame

open NumberField _root_.Algebra HarrisPolarizedWeilLevel

/-- The Kottwitz index tests for every Harris CM datum in universe `0` and every
finite-dimensional coefficient over a field with a specified embedding into `ℂ`. -/
def HarrisKottwitzIndexRealTestsEveryDatumStatement : Prop :=
  ∀ {E F A : Type}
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
    {L' : Type} [Field L'] [Algebra ℚ L'] [Algebra L' ℂ]
    {W : Type} [AddCommGroup W] [Module L' W] [FiniteDimensional L' W]
    (ρ : (D.rationalInvolution.baseChange L').AlgebraicRepresentation W),
    KottwitzReal.HarrisKottwitzIndexRealTestsStatement.{0, 0, 0, 0, 0} D C ρ

/-- The Galois statement on every Harris CM datum satisfying the rank or signature
alternative for the index tests, with Galois representations in universe `uV`. -/
def HarrisCohomologicalTransferGaloisEveryAdmissibleSignatureDatumStatement : Prop :=
  ∀ {E F A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
    [Algebra E F] [IsQuadraticExtension E F]
    [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
    {r : ℕ} (D : CentralSimpleUnitaryData E F A (r + 1))
    {L : Type} [Field L] [NumberField L] [IsCMField L]
    [IsQuadraticExtension ℚ L] [Algebra L F]
    {τ₀ : L →+* ℂ}
    (C : HarrisSignatureCharts D.toSecondKindInvolution (r + 1)
      (harrisCMSection E (algebraMap L F) τ₀))
    [Module.Finite ℚ A],
    (3 ≤ r + 1 ∨ ∃ τ, τ ≠ C.distinguished) →
    HarrisCohomologicalTransferGaloisStatement.{uV} D C

/-- The cohomological-transfer reduction with the real input supplied by the index
tests on the rank and signature range where they apply. The remaining premises
are those of `HarrisCohomologicalTransferGaloisReductionStatement`. -/
def HarrisCohomologicalTransferIndexGaloisReductionStatement : Prop :=
  DivisionCMRepresentabilityEveryDatumStatement →
  CMHarrisKottwitzRegularSupportLefschetzAutomorphicTraceEveryDatumStatement.{wS, wR} →
  CMHarrisLambdaLevelFrobeniusPurityEveryDatumStatement.{wS, wR} →
  CMHarrisRegularSupportAutomorphicIsolationEveryDatumStatement →
  HarrisKottwitzIndexRealTestsEveryDatumStatement →
  KottwitzLocal.RegularStableOrbitalMatchingOnAllStatement.{0, 0, 0, 0} →
  Langlands.LinearAlgebra.BoundedGradedIsolatedTraceStatement.{0, 0} →
  Langlands.GaloisRepresentation.HarrisAlgebraicClosureNormalizationStatement.{uV, 0, 0} →
  HarrisCohomologicalTransferGaloisEveryAdmissibleSignatureDatumStatement.{uV}

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame
