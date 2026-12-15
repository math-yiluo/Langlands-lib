import Langlands.Shimura.PEL.HarrisKottwitzVirtualAtPDifferences
import Langlands.Shimura.PEL.HarrisKottwitzVirtualFiniteComparison
import Langlands.Shimura.PEL.HarrisKottwitzVirtualCartierSkew
import Langlands.Shimura.PEL.HarrisKottwitzCoherentSource
import Langlands.Shimura.PEL.HarrisKottwitzLefschetzResidueFields
/-! # Existence of local differences at the distinguished prime -/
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

section Residue
variable {K : Type} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]
    {v : FinitePlacesAbove K (rationalPrimePlace p)}
local notation "k₀" => ResidueField (CMIntegralTraitRing v.1)
local notation "κ" => LocalResidueClosure v.1
private theorem traitResidueRingChar :
    ringChar k₀ = p := by
  let _ := v.2
  exact (placeResidueField_ringChar v.1).trans
    ((residueCharacteristic_eq_of_liesOver (rationalPrimePlace p) v.1).trans
      (residueCharacteristic_eq_of_natCast_mem Fact.out (natCast_mem_rationalPrimePlace p)))

private theorem geometricChar : CharP κ p := by
  let _ : CharP k₀ p := Eq.mp (congrArg (CharP k₀) (traitResidueRingChar (v := v)))
    (ringChar.charP k₀)
  exact (localGeometricResidueMap v.1).charP_iff (localGeometricResidueMap v.1).injective p |>.mp
    inferInstance
private theorem geometricClosed : IsAlgClosed κ := by
  let := placeClosedResidueAlgebra v.1
  let := placeClosedResidue_isAlgClosure v.1
  exact IsAlgClosure.isAlgClosed (ResidueField (CMIntegralTraitRing v.1))

end Residue

theorem harrisKottwitzVirtualAtPDifferences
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
    {c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n}
    {θ : ℂ →+* PadicAlgCl p} (B : GeometricChart c θ)
    (t : KottwitzTriple D p U.field.Carrier) :
    HarrisKottwitzVirtualAtPDifferencesStatement D C P v hAway U B t := by
  intro hD hadm Z
  let := geometricChar (v := v)
  let := geometricClosed (v := v)
  obtain ⟨d, ⟨cD⟩⟩ := VirtualDieudonne.exists_coherentSource p (LocalResidueClosure v.1)
  let Δ := d.withDual cD
  have hm := hadm.matching.2.2
  refine ⟨Δ, ?_⟩
  apply exists_atP_change U t hm Z Δ hD hadm.regular hadm.cocharacter.1
    (VirtualDatum.alternatingFrame_of_coherent P Z.X.dualWitness d cD Z.X.polarization
      Z.X.isPolarization)
  let := (unramified U (LocalResidueClosure v.1)).embedding.toAlgebra
  obtain ⟨f⟩ := nonempty_frame U t.delta Z.X.toVirtualTwist Z.X.action d
    (initial U t hm Z hD Δ hadm.regular)
  exact ⟨f.η, f.injective, f.span, f.frobenius⟩

end Langlands.Shimura.PEL.KottwitzPointCount
