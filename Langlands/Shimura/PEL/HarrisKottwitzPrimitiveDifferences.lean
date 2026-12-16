import Langlands.Shimura.PEL.HarrisKottwitzRegularVirtualReferenceProof
import Langlands.Shimura.PEL.HarrisKottwitzVirtualAwayDifferencesProof
import Langlands.Shimura.PEL.HarrisKottwitzVirtualAtPDifferencesProof
import Langlands.Shimura.PEL.HarrisKottwitzFibreAtP

/-! # Local differences in the realization used for fixed points -/
open CategoryTheory AlgebraicGeometry IsLocalRing NumberField
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.Cohomology.EtaleSmoothProperInertia Langlands.GaloisRepresentation
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.PrimeLocalIntegers
open Langlands.Shimura.PEL.HarrisKottwitz Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.PEL.KottwitzPointCount

open CentralSimpleUnitaryData

open KottwitzGlobal KottwitzLocal KottwitzDual KottwitzUnramified

private local instance {p : ℕ} [Fact p.Prime] (J : PadicField.{0} p) : CharZero J.Carrier :=
  Algebra.charZero_of_charZero (Padic p) J.Carrier

open VirtualReference VirtualWitt

variable
    {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
    {L : Type} [Field L] [NumberField L] [IsCMField L] [Algebra.IsQuadraticExtension ℚ L]
    [Algebra L K] {τ₀ : L →+* ℂ}
    {p : ℕ} [Fact p.Prime] {r : ℕ}
    [IsCMField K] [Module.Finite ℚ A]
    {C : HarrisSignatureCharts D.toSecondKindInvolution n
      (harrisCMSection E (algebraMap L K) τ₀)}
    {U : FrobeniusExtension.{0} p r}
    {c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n}
    {θ : ℂ →+* PadicAlgCl p} {B : GeometricChart c θ}
    {t : KottwitzTriple D p U.field.Carrier}

namespace VirtualAdmissible

omit [IsScalarTower E K A] [IsCMField K] [Module.Finite ℚ A] in
/-- Reindex admissibility along an equality of periods, leaving the entries unchanged. -/
theorem atPeriod (H : VirtualAdmissible U C B t) {s : ℕ} (e : r = s) :
    VirtualAdmissible (periodExtension U e) C B t := by
  subst s
  exact H

variable {h : RationalProfiniteIntegerAdeleComparison}
    (P : Prerequisites.{0}) (v : FinitePlacesAbove K (rationalPrimePlace p))
    (hAway : PrimeToRationalProfiniteIntegerAdeleComparison h p)

/-- Choose a reference of the rational type of an admissible triple. -/
def reference (hD : D.IsDivision) (H : VirtualAdmissible U C B t) :
    VirtualReference C P v r hAway t.rational :=
  (harrisKottwitzRegularVirtualReference D C P v hAway U t.rational hD
    ⟨H.period, H.matching.1, H.regular, H.multiplier, t.delta, H.lattice, H.matching.2.2⟩).some

variable {P v hAway}
open private geometricChar geometricClosed from
  Langlands.Shimura.PEL.HarrisKottwitzVirtualAtPDifferencesProof

set_option maxRecDepth 4000
set_option synthInstance.maxHeartbeats 300000

omit [IsCMField K] in
/-- Compute the two local differences on the same reference, with the
primitive source and coherent dual used by the fixed point realization. -/
theorem primitive_differences (hD : D.IsDivision) (H : VirtualAdmissible U C B t)
    (compatibility : RelativeFiniteWeilTransitionStatement.{0})
    (Z : VirtualReference C P v r hAway t.rational) :
    ∃ β, Z.Differences compatibility U t (fixedPointDieudonne v) β := by
  obtain ⟨a, ha, hm⟩ := harrisKottwitzVirtualAwayDifferences D C P v hAway compatibility t Z
    hD H.regular H.matching.2.1
  let := geometricChar (v := v)
  let := geometricClosed (v := v)
  let d := VirtualDieudonne.primitiveSource p (LocalResidueClosure v.1)
  let w := (VirtualDieudonne.primitiveSource_coherentDual p (LocalResidueClosure v.1)).some
  let Δ := fixedPointDieudonne v
  have hN := H.matching.2.2
  have hp : HasAtPChange U t Z Δ := by
    apply exists_atP_change U t hN Z Δ hD H.regular H.cocharacter.1
      (VirtualDatum.alternatingFrame_of_coherent P Z.X.dualWitness d w Z.X.polarization
        Z.X.isPolarization)
    let := (VirtualWitt.unramified U (LocalResidueClosure v.1)).embedding.toAlgebra
    obtain ⟨f⟩ := nonempty_frame U t.delta Z.X.toVirtualTwist Z.X.action d
      (initial U t hN Z hD Δ H.regular)
    exact ⟨f.η, f.injective, f.span, f.frobenius⟩
  obtain ⟨b, hb⟩ := hp
  exact ⟨⟨a, b, ha⟩, hm, hb⟩

end VirtualAdmissible
end Langlands.Shimura.PEL.KottwitzPointCount
