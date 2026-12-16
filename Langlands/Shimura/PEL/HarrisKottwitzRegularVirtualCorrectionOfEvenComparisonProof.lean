import Langlands.Shimura.PEL.HarrisKottwitzRegularVirtualCorrectionOfEvenComparison
import Langlands.Shimura.PEL.HarrisKottwitzRegularVirtualParityReductionProof

/-! # Proof of regular virtual correction from the even-degree comparison -/

open NumberField
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.Cohomology.EtaleSmoothProperInertia Langlands.GaloisRepresentation
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.PrimeLocalIntegers
open Langlands.Shimura.PEL.HarrisKottwitz Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

set_option autoImplicit false

namespace Langlands.Shimura.PEL.KottwitzPointCount

open CentralSimpleUnitaryData
open KottwitzGlobal KottwitzLocal KottwitzDual KottwitzUnramified

private local instance {p : ℕ} [Fact p.Prime] (J : PadicField.{0} p) : CharZero J.Carrier :=
  Algebra.charZero_of_charZero (Padic p) J.Carrier

theorem harrisKottwitzRegularVirtualCorrectionOfEvenComparison
    {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    [Module.Finite ℚ A] [IsCMField K] {n : ℕ} (D : CentralSimpleUnitaryData E K A n)
    {L : Type} [Field L] [NumberField L] [IsCMField L] [Algebra.IsQuadraticExtension ℚ L]
    [Algebra L K] {τ₀ : L →+* ℂ}
    (C : HarrisSignatureCharts D.toSecondKindInvolution n
      (harrisCMSection E (algebraMap L K) τ₀))
    {p : ℕ} [Fact p.Prime] (P : Prerequisites.{0})
    (v : FinitePlacesAbove K (rationalPrimePlace p)) {r : ℕ}
    {h : RationalProfiniteIntegerAdeleComparison}
    (hAway : PrimeToRationalProfiniteIntegerAdeleComparison h p)
    (U : FrobeniusExtension.{0} p r)
    (compatibility : RelativeFiniteWeilTransitionStatement.{0})
    {c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n}
    {θ : ℂ →+* PadicAlgCl p} (B : GeometricChart c θ)
    (t : KottwitzTriple D p U.field.Carrier) :
    HarrisKottwitzRegularVirtualCorrectionOfEvenComparisonStatement D C P v hAway U compatibility B t := by
  intro compareEven hD hadm Z
  apply (harrisKottwitzRegularVirtualParityReduction D C P v hAway U compatibility B t hD hadm Z).mpr
  intro heven
  obtain ⟨Δ, b₀, bₚ, ⟨frame⟩, hmatch, hsigns⟩ := compareEven hD hadm Z heven
  refine ⟨Δ, ?_⟩
  exact VirtualReference.RationalAwayFrame.exists_differences compatibility U t Z hD
    hadm.regular hadm.matching.2.1 Δ b₀ bₚ frame hmatch hsigns

end Langlands.Shimura.PEL.KottwitzPointCount
