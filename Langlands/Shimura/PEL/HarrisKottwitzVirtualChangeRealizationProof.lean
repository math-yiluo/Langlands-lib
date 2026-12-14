import Langlands.Shimura.PEL.HarrisKottwitzVirtualChangeRealization
import Langlands.Shimura.PEL.HarrisKottwitzVirtualChangePolarizationProof
import Langlands.Shimura.PEL.HarrisKottwitzVirtualChangeCommutantProof
import Langlands.Shimura.PEL.HarrisKottwitzVirtualAtPTransport
import Langlands.Shimura.PEL.HarrisKottwitzVirtualRepolarize
import Langlands.Shimura.PEL.HarrisKottwitzVirtualAwayTransport
/-! # Realization of any global lift of regular virtual differences -/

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

open KottwitzLocal

private local instance {p : ℕ} [Fact p.Prime] (J : PadicField.{0} p) : CharZero J.Carrier :=
  Algebra.charZero_of_charZero (Padic p) J.Carrier

theorem harrisKottwitzVirtualChangeRealization
    {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    {n : ℕ} (D : CentralSimpleUnitaryData E K A n)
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
    (t : KottwitzTriple D p U.field.Carrier)
    (Z : VirtualReference C P v r hAway t.rational)
    (Δ : VirtualDieudonne p (LocalResidueClosure v.1)) :
    HarrisKottwitzVirtualChangeRealizationStatement D C P v hAway U compatibility t Z Δ := by
  intro hD hreg β b hm hb
  obtain ⟨q, hp⟩ := harrisKottwitzVirtualChangePolarization Z hD hreg b hb.2.2
  have hc := harrisKottwitzVirtualChangeCommutant D t.rational hD
  refine ⟨Z.repolarize b q hp, Z.changedBy_repolarize q U t b hp,
    Z.realizes_repolarize q U t b hp compatibility Δ ?_ ?_⟩
  · exact Z.matchesAway_of_localizes hD hb hm.1 (VirtualChange.conjugation D t.rational hD)
      (fun _ => rfl) (hc hreg) q
  · exact Z.matchesAtP_of_equivalent hD hreg hc hb.2.1 hm.2 q

end Langlands.Shimura.PEL.KottwitzPointCount
