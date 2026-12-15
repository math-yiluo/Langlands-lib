import Langlands.Shimura.PEL.HarrisKottwitzCoherentFrame
import Langlands.Shimura.PEL.HarrisKottwitzCoherentSource
import Langlands.Shimura.PEL.HarrisKottwitzTraitReduction
import Langlands.Shimura.PEL.HarrisKottwitzTraitCrystal

/-! # Integral period frames at trait fixed points -/
open CategoryTheory AlgebraicGeometry IsLocalRing NumberField
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.Cohomology.EtaleSmoothProperInertia Langlands.GaloisRepresentation
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.PrimeLocalIntegers
open Langlands.Shimura.PEL.HarrisKottwitz Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.PEL.KottwitzPointCount

open CentralSimpleUnitaryData

variable {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K] [IsCMField K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
    {L : Type} [Field L] [NumberField L] [IsCMField L] [Algebra.IsQuadraticExtension ℚ L]
    [Algebra L K] {τ₀ : L →+* ℂ}
    {C : HarrisSignatureCharts D.toSecondKindInvolution n
      (harrisCMSection E (algebraMap L K) τ₀)}
    {p : ℕ} [Fact p.Prime] {P : Prerequisites.{0}}
    {v : FinitePlacesAbove K (rationalPrimePlace p)} {r : ℕ}

open HarrisKottwitzPrimeLocalTuple.IntegralRepresentation
open private FixedTuple.traitGeometricResidueChar
  FixedTuple.traitResidueRingChar from
  Langlands.Shimura.PEL.HarrisKottwitzTraitVirtualGenuineFrobenius

local notation "κ" => LocalResidueClosure v.1
open HarrisKottwitzPrimeLocalTuple

variable {Dat : HarrisKottwitzPrimeLocalDatum D C p}
    {h : RationalProfiniteIntegerAdeleComparison}
    {hAway : PrimeToRationalProfiniteIntegerAdeleComparison h p}
    {compatibility : RelativeFiniteWeilTransitionStatement.{0}}
    {U W : TameLevel D p}
    {RW : IntegralRepresentation Dat P hAway compatibility W} {a b : W ⟶ U} {m : ℕ}
    {y : traitGeometricBase v ⟶ RW.scheme}
    (t : FixedTuple RW a b (traitGeometricFrobenius v m) y)

local notation "k₀" => ResidueField (CMIntegralTraitRing v.1)
local notation "e₀" => FiniteField.frobeniusExponent k₀
local notation "X₀" => t.representative.tuple
local notation "u₀" => t.virtualIso.tupleIso.scalar

namespace CrystalPeriod
open KottwitzLocal KottwitzUnramified KottwitzUnramified.PadicCharts
open IsDedekindDomain.HeightOneSpectrum
set_option maxRecDepth 4000
attribute [local instance] coefficientAlgebra
private local instance : CharP κ p := FixedTuple.traitGeometricResidueChar (v := v)
private local instance : IsAlgClosed κ := by
  let := placeClosedResidueAlgebra v.1
  let := placeClosedResidue_isAlgClosure v.1
  exact IsAlgClosure.isAlgClosed k₀

/-- Write the structure map as the spectrum of the prime-local reduction. -/
def traitTuple : HarrisKottwitzPrimeLocalTuple Dat P
    (Spec.map (CommRingCat.ofHom (traitReduction v))) where
  abelian := (X₀).abelian
  projective := (X₀).projective
  dimension := (X₀).dimension
  dualWitness := (X₀).dualWitness
  polarization := (X₀).polarization
  isPolarization := (X₀).isPolarization
  action := (X₀).action
  rosati := (X₀).rosati
  determinant := by rw [← traitReduction_spec]; exact (X₀).determinant

omit [IsTotallyComplex K] [IsCMField K] in
private theorem traitAlgebraic : letI := ZMod.algebra κ p; Algebra.IsAlgebraic (ZMod p) κ := by
  let := placeClosedResidueAlgebra v.1
  let := placeClosedResidue_isAlgClosure v.1
  let : CharP k₀ p := Eq.mp (congrArg (CharP k₀) (FixedTuple.traitResidueRingChar (v := v)))
    (ringChar.charP k₀)
  let : Algebra (ZMod p) k₀ := ZMod.algebra k₀ p
  let : Algebra (ZMod p) κ := ZMod.algebra κ p
  let : Module.Finite (ZMod p) k₀ := Module.Finite.of_finite
  exact Algebra.IsAlgebraic.trans (ZMod p) k₀ κ

variable {c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n}
  {θ : ℂ →+* PadicAlgCl p}

/-- Integral coordinates for the crystalline realization of a fixed tuple. -/
def traitTupleFrame (Z : FrobeniusExtension.{0} p (e₀ * m))
    (d : VirtualDieudonne.FiniteSource p κ) (w : d.D.CoherentDual)
    (hm : 0 < m) (B : GeometricChart c θ)
    (hv : v = harrisPlace p θ C.distinguishedEmbedding)
    (hu : IsUnramifiedAt (rationalPrimePlace p) K) (Kp : PrimeLocalHyperspecialLevel D C p Dat) :
    TupleFrame (traitTuple t) (d.withDual w) Z t.traitFrobenius (coefficient_fixed (k := κ) Z) := by
  classical
  letI : Algebra (PrimeLocalIntegers p) κ := ((traitReduction v).comp
    (algebraMap (PrimeLocalIntegers p) (PrimeLocalRingOfIntegers K p))).toAlgebra
  let r := (exists_traitReduction v θ C.distinguishedEmbedding hv).choose
  have hf := (exists_traitReduction v θ C.distinguishedEmbedding hv).choose_spec
  have h := (traitVirtualTwist t hm).exists_periodBasis d (Module.finBasis _ _)
  let b := h.choose
  have hb : (traitVirtualTwist t hm).PeriodBasis d b := h.choose_spec
  unfold VirtualTwist.PeriodBasis at hb
  rw [traitVirtualTwist_frobenius] at hb
  refine coherentTupleFrame r (traitTuple t) Z d w B (Dat.completedOrderChart c.charts) hu Kp b
    t.traitFrobenius t.traitFrobenius_commute hf (traitAlgebraic (v := v)) hb
    (traitVirtualTwist t hm).period_pos u₀ ?_
  rw [virtualMultiplier_trait]
  exact t.traitFrobenius_polarization

end CrystalPeriod
end Langlands.Shimura.PEL.KottwitzPointCount
