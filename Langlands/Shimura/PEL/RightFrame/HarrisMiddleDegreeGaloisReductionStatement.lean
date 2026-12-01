import Langlands.Shimura.PEL.RightFrame.HarrisMiddleDegreeGaloisStatement
import Langlands.Galois.HarrisMiddleDegreeNormalizationStatement

/-! # Reduction of the middle-degree Galois representation of Clozel's transfer

`HarrisMiddleDegreeGaloisReductionStatement` says that the middle-degree Galois
statement `HarrisMiddleDegreeGaloisStatement` for the division datum `D` and the Harris
charts `C` follows from:

* Kottwitz's trace identity without purity
  (`RightFrame.CMHarrisKottwitzTraceIdentityStatement`) and the vanishing outside the
  middle degree (`CMHarrisKottwitzRegularVanishingStatement`), for every coefficient
  system and every small level;
* the level comparisons `CMHarrisLambdaLevelComparisonsStatement`, for every coefficient
  system and every small level;
* the good primes `HarrisMiddleDegreeGoodPrimesStatement`;
* the arithmetic normalization `HarrisMiddleDegreeNormalizationStatement` of a
  middle-degree multiplicity space.

The statement is not proved here. See `HarrisMiddleDegreeGaloisReductionStatement.md`.
-/

noncomputable section

universe wS wR uV

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame

open NumberField _root_.Algebra Langlands.AbelianScheme HarrisPolarizedWeilLevel
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open Langlands.Shimura.Coefficients Langlands.Geometry
open Langlands.Global AdelicFunctoriality
open Langlands.Shimura.CompactOpenLevel Langlands.Shimura.RestrictedLevelColimit
open Langlands.Shimura.SmallLevelGaloisTower

variable {E F A : Type}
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
  [Module.Finite ℚ A]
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
  (existence : RelativeDualSchemeExistenceStatement.{0})
  (geometry : RelativeDualSchemeGeometryStatement.{0})
  (hRigid : ∀ U : SmallCMLevel D, CMGeometricCoarseRigidity D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    compatibility h htor U.obj)

/-- **Reduction of the middle-degree Galois statement.** Kottwitz's trace identity
without purity and the vanishing outside the middle degree (for every coefficient system
`ρ` over a number field and every small level `U`), the level comparisons (for every `ρ`
and `U`), the good primes for `D`, and the arithmetic normalization of a middle-degree
multiplicity space (with the carrier of the output in the universe `uV`, spectra and
multiplicity spaces in the universe `0`) give `HarrisMiddleDegreeGaloisStatement`. The
statement is not proved here. -/
def HarrisMiddleDegreeGaloisReductionStatement : Prop :=
  (∀ {K : Type} [Field K] [NumberField K]
      {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
      (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)
      (U : SmallCMLevel D),
      CMHarrisKottwitzTraceIdentityStatement.{wS, wR} D C preservation composition
        unitCoherence associativity comparison symmetry stability square universality
        dualityNaturality polarizationStability compatibility h htor q ρ existence geometry
        hRigid U) →
  (∀ {K : Type} [Field K] [NumberField K]
      {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
      (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)
      (U : SmallCMLevel D),
      CMHarrisKottwitzRegularVanishingStatement.{wS, wR} D C preservation composition
        unitCoherence associativity comparison symmetry stability square universality
        dualityNaturality polarizationStability compatibility h htor q ρ existence geometry
        hRigid U) →
  (∀ {K : Type} [Field K] [NumberField K]
      {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
      (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)
      (U : SmallCMLevel D),
      CMHarrisLambdaLevelComparisonsStatement.{wS, wR} D C preservation composition
        unitCoherence associativity comparison symmetry stability square universality
        dualityNaturality polarizationStability compatibility h htor q existence geometry
        hRigid ρ U) →
  HarrisMiddleDegreeGoodPrimesStatement D →
  Langlands.GaloisRepresentation.HarrisMiddleDegreeNormalizationStatement.{uV, 0, 0} →
  HarrisMiddleDegreeGaloisStatement.{wS, wR, uV} D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q existence geometry hRigid

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame
