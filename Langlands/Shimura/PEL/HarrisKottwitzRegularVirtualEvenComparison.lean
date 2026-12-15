import Langlands.Shimura.PEL.HarrisKottwitzRegularVirtualOccurrence

import Langlands.Shimura.PEL.HarrisKottwitzVirtualRationalAway
/-! # Norm comparison for even degree in regular virtual correction -/
open CategoryTheory AlgebraicGeometry IsLocalRing NumberField
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.Cohomology.EtaleSmoothProperInertia Langlands.GaloisRepresentation
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.PrimeLocalIntegers
open Langlands.Shimura.PEL.HarrisKottwitz Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.PEL.KottwitzPointCount

open CentralSimpleUnitaryData

open KottwitzGlobal KottwitzLocal KottwitzDual KottwitzUnramified

private local instance {p : ℕ} [Fact p.Prime] (J : PadicField.{0} p) : CharZero J.Carrier :=
  Algebra.charZero_of_charZero (Padic p) J.Carrier

def HarrisKottwitzRegularVirtualEvenComparisonStatement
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
    (t : KottwitzTriple D p U.field.Carrier) : Prop :=
  D.IsDivision → VirtualAdmissible U C B t →
    ∀ Z : VirtualReference C P v r hAway t.rational,
      Even (Module.finrank ℚ E * n) →
      ∃ (Δ : VirtualDieudonne p (LocalResidueClosure v.1))
        (b₀ bₚ : VirtualChange (D := D) t.rational),
        Nonempty (VirtualReference.RationalAwayFrame t Z compatibility b₀) ∧
        Z.X.MatchesAtP U Δ t.delta (Z.ρ bₚ.val.val) ∧
        (bₚ.EvenAt L ℚ_[p] 1 ↔ (b₀.EvenAt L ℚ_[p] 1 ↔ b₀.EvenAt L ℝ 1))

end Langlands.Shimura.PEL.KottwitzPointCount
