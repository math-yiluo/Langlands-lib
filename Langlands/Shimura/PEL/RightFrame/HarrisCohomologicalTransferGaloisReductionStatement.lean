import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzRegularIsolation
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzRegularLefschetz
import Langlands.Shimura.PEL.RightFrame.HarrisCohomologicalTransferGaloisStatement
import Langlands.Shimura.PEL.RightFrame.HarrisEvenGeometricMultiplicityAssemblyStatement
import Langlands.Shimura.PEL.HarrisKottwitzRegularRealTests
import Langlands.Shimura.Unitary.KottwitzRegularSphericalFundamentalLemma
import Langlands.LinearAlgebra.IsolatedTrace
import Langlands.Galois.HarrisAlgebraicClosureNormalizationStatement

/-! # The Galois representation of a cohomological transfer

The four every-datum statements quantify the Lefschetz trace identity, level purity,
automorphic isolation and real tests over the Harris CM data in universe `0`. The
reduction combines them with representability, regular orbital matching, the bounded
graded trace lemma and arithmetic normalization. See
`HarrisCohomologicalTransferGaloisReductionStatement.md` for sources and the role of each
premise.
-/

noncomputable section

universe wS wR uV

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame

open NumberField _root_.Algebra Langlands.AbelianScheme HarrisPolarizedWeilLevel
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open Langlands.Shimura.Coefficients Langlands.Geometry
open Langlands.Global AdelicFunctoriality

/-- **The Lefschetz–automorphic trace identity for Hecke elements of regular support on every
datum.** `CMHarrisKottwitzRegularSupportLefschetzAutomorphicTraceStatement` for every Kottwitz
datum in universe `0`, all its geometric inputs, every coefficient `ρ` and every small level `U`. -/
def CMHarrisKottwitzRegularSupportLefschetzAutomorphicTraceEveryDatumStatement : Prop :=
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
    [Module.Finite ℚ A] {K : Type} [Field K] [NumberField K]
    {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
    (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)
    (existence : RelativeDualSchemeExistenceStatement.{0})
    (geometry : RelativeDualSchemeGeometryStatement.{0})
    (hRigid : ∀ U : SmallCMLevel D, CMGeometricCoarseRigidity D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      compatibility h htor U.obj)
    (U : SmallCMLevel D),
    CMHarrisKottwitzRegularSupportLefschetzAutomorphicTraceStatement.{wS, wR} D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q ρ existence geometry
      hRigid U

/-- **Purity of the level cohomology on every datum.** `CMHarrisLambdaLevelFrobeniusPurityStatement`
for every Kottwitz datum in universe `0`, all its geometric inputs, every coefficient `ρ` and
every small level `U`. -/
def CMHarrisLambdaLevelFrobeniusPurityEveryDatumStatement : Prop :=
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
    [Module.Finite ℚ A] {K : Type} [Field K] [NumberField K]
    {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
    (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)
    (existence : RelativeDualSchemeExistenceStatement.{0})
    (geometry : RelativeDualSchemeGeometryStatement.{0})
    (hRigid : ∀ U : SmallCMLevel D, CMGeometricCoarseRigidity D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      compatibility h htor U.obj)
    (U : SmallCMLevel D),
    CMHarrisLambdaLevelFrobeniusPurityStatement.{wS, wR} D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q ρ existence geometry
      hRigid U

/-- **Automorphic isolation by a Hecke element with regular powers on every datum.**
`CMHarrisRegularSupportAutomorphicIsolationStatement` for every Kottwitz datum in universe `0`,
every coefficient `ρ` and every small level `U`. -/
def CMHarrisRegularSupportAutomorphicIsolationEveryDatumStatement : Prop :=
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
    [Module.Finite ℚ A] {K : Type} [Field K] [NumberField K]
    {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
    (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)
    (U : SmallCMLevel D),
    CMHarrisRegularSupportAutomorphicIsolationStatement D C ρ U

/-- **The regular real tests on every datum.** `HarrisKottwitzRegularRealTestsStatement` for every
Kottwitz datum in universe `0` and every finite-dimensional coefficient over a field `L'` with
`L' → ℂ`. -/
def HarrisKottwitzRegularRealTestsEveryDatumStatement : Prop :=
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
    {L' : Type} [Field L'] [_root_.Algebra ℚ L'] [_root_.Algebra L' ℂ]
    {W : Type} [AddCommGroup W] [Module L' W] [FiniteDimensional L' W]
    (ρ : (D.rationalInvolution.baseChange L').AlgebraicRepresentation W),
    KottwitzReal.HarrisKottwitzRegularRealTestsStatement.{0, 0, 0, 0, 0} D C ρ

/-- **The Galois representation of a cohomological transfer from named premises.**
The trace and purity arguments are from Kottwitz (1992), §§5–6, pp. 661–664. The transfer
and arithmetic normalization are from Clozel (1991), pp. 141–144, with the CM chart of
Harris (1997), §§1–2, pp. 79–80 and 88–89. Representability on every division datum, the
Lefschetz–automorphic trace identity for Hecke elements of regular support, the purity of the
level cohomology and the automorphic isolation on every datum, the regular real tests on every
datum, the regular matching of Kottwitz's test functions on every chart (the conclusion of
`RegularSimilitudeSphericalFundamentalLemmaImpliesKottwitz`), the bounded isolated-trace lemma
and the arithmetic normalization over `ℚ̄_ℓ` imply
`HarrisCohomologicalTransferGaloisEveryDatumStatement`. The intended argument uses the geometric
inputs of `harrisEvenGeometricMultiplicityAssembly` and the local factorization
`π_f ≅ π_{p₀} ⊗ π^{p₀}` used by `harrisMiddleDegreeGaloisReduction`. It reads the transfer
polynomial at the count place, transports the Galois action by CM conjugation, and applies
normalization to the cofinite Euler identities to obtain `IsClozelAssociatedAt`. -/
def HarrisCohomologicalTransferGaloisReductionStatement : Prop :=
  DivisionCMRepresentabilityEveryDatumStatement →
  CMHarrisKottwitzRegularSupportLefschetzAutomorphicTraceEveryDatumStatement.{wS, wR} →
  CMHarrisLambdaLevelFrobeniusPurityEveryDatumStatement.{wS, wR} →
  CMHarrisRegularSupportAutomorphicIsolationEveryDatumStatement →
  HarrisKottwitzRegularRealTestsEveryDatumStatement →
  KottwitzLocal.RegularStableOrbitalMatchingOnAllStatement.{0, 0, 0, 0} →
  Langlands.LinearAlgebra.BoundedGradedIsolatedTraceStatement.{0, 0} →
  Langlands.GaloisRepresentation.HarrisAlgebraicClosureNormalizationStatement.{uV, 0, 0} →
  HarrisCohomologicalTransferGaloisEveryDatumStatement.{uV}

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame
