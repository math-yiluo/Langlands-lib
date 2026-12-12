import Langlands.Shimura.PEL.HarrisKottwitzTraitVirtualGenuineFrobenius
import Langlands.Shimura.PEL.HarrisKottwitzTraitVirtualPolarization

/-! # Unframed polarized virtual objects in the Harris PEL setting -/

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

variable {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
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
open private FixedTuple.traitGeometricSpectrumChar FixedTuple.traitFrobenius_eq_prime_iterate
  FixedTuple.traitPrimeLocalFrobenius_eq_virtual FixedTuple.traitResidueRingChar from
  Langlands.Shimura.PEL.HarrisKottwitzTraitVirtualGenuineFrobenius

local notation "κ" => LocalResidueClosure v.1
local notation "Sκ" => Spec (CommRingCat.of κ)
local notation "hc" => FixedTuple.traitGeometricSpectrumChar (v := v)

variable (v r) in
/-- The arithmetic pullback and its identification, before imposing any action. -/
structure VirtualTwist where
  period_pos : 0 < r
  abelian : AbelianScheme Sκ
  φ : Sκ ⟶ Sκ
  arithmetic : φ = (Sκ).iterateFrobenius Fact.out hc r
  twist : (CoefficientExtension.of ((baseChange φ).obj abelian) : PrimeToPCategory p Sκ) ≅
    CoefficientExtension.of abelian

namespace VirtualTwist

variable (X : VirtualTwist v r)

/-- The prime-local Frobenius, retaining the power formula for base extension. -/
abbrev frobeniusP : EndP p X.abelian :=
  virtualFrobeniusP X.φ hc r X.arithmetic X.twist

/-- First apply relative Frobenius, then the identification of the twist. -/
def frobeniusIso : Rationalization.of X.abelian ≅ Rationalization.of X.abelian :=
  ((isIsogeny_relativeFrobenius Fact.out r X.arithmetic X.abelian).rationalIso
    (relativeFrobenius Fact.out hc r X.arithmetic X.abelian)).trans
      ((primeToPRationalization p Sκ).mapIso X.twist)

abbrev frobenius : End0 X.abelian := End.of X.frobeniusIso.hom

omit [IsTotallyComplex K] in
theorem rational_frobeniusP : endPToEnd0 p X.abelian X.frobeniusP = X.frobenius := by
  apply End.ext
  change homPToHom0 p _ _ (compP p _ _ _
    (homToHomP p (relativeFrobenius Fact.out hc r X.arithmetic X.abelian)) X.twist.hom) = _
  rw [homPToHom0_compP, homPToHom0_homToHomP]
  rfl

end VirtualTwist

/-- The full multiplier, retaining the prime-local unit. -/
def virtualMultiplier (r : ℕ) (u : (PrimeLocalIntegers p)ˣ) : ℚˣ :=
  Units.mk0 ((p : ℚ) ^ r) (pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)) *
    Units.map (toRat p).toMonoidHom u

/-- A rationally polarized virtual `A`-object without a level or a choice of local realizations. -/
structure VirtualDatum (C : HarrisSignatureCharts D.toSecondKindInvolution n
      (harrisCMSection E (algebraMap L K) τ₀)) (P : Prerequisites.{0})
    (v : FinitePlacesAbove K (rationalPrimePlace p)) (r : ℕ) extends VirtualTwist v r where
  dimension : HarrisTaylor.PrescribedRelativeDimension E abelian n
  action : A →ₐ[ℚ] End0 abelian
  commute : ∀ a : A, Commute toVirtualTwist.frobenius (action a)
  dualWitness : DualWitness abelian
  polarization : Hom0 abelian (dualWitness.dual P)
  isPolarization : ∃ (d : ℕ) (μ : abelian ⟶ dualWitness.dual P),
    0 < d ∧ dualWitness.IsPolarization P μ ∧ homToHom0 μ = (d : ℚ) • polarization
  rosati : ∀ a : A,
    comp0 _ _ _ (action a).asHom polarization = comp0 _ _ _ polarization
      (dualWitness.rationalMap P dualWitness (action ((D.harrisHodgePELAlgebra C).involution a)).asHom)
  scalar : (PrimeLocalIntegers p)ˣ
  polarized : dualWitness.rationalPullback P dualWitness toVirtualTwist.frobeniusIso.hom
    polarization = (virtualMultiplier r scalar : ℚ) • polarization

namespace VirtualDatum

variable (X : VirtualDatum C P v r)

abbrev multiplier : ℚˣ := virtualMultiplier r X.scalar

/-- Rational morphisms of the underlying virtual objects with algebra action. -/
def Intertwines (Y : VirtualDatum C P v r) (f : Hom0 X.abelian Y.abelian) : Prop :=
  comp0 _ _ _ X.frobeniusIso.hom f = comp0 _ _ _ f Y.frobeniusIso.hom ∧
  ∀ a : A, comp0 _ _ _ (X.action a).asHom f = comp0 _ _ _ f (Y.action a).asHom

end VirtualDatum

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

/-- Forget both translated levels and keep the original period. -/
def traitVirtualTwist (hm : 0 < m) : VirtualTwist v (e₀ * m) where
  period_pos := Nat.mul_pos (by
    have hcard := FiniteField.card_eq_ringChar_pow_frobeniusExponent k₀
    by_contra he
    rw [show e₀ = 0 by omega, pow_zero] at hcard
    exact (Finite.one_lt_card (α := k₀)).ne' hcard) hm
  abelian := (X₀).abelian
  φ := (traitGeometricFrobenius v m).hom.left
  arithmetic := FixedTuple.traitFrobenius_eq_prime_iterate m
  twist := t.virtualIso.tupleIso.iso

theorem traitVirtualTwist_frobenius (hm : 0 < m) :
    (traitVirtualTwist t hm).frobenius = t.traitFrobenius := by
  rw [← VirtualTwist.rational_frobeniusP, ← t.endPToEnd0_traitPrimeLocalFrobenius,
    FixedTuple.traitPrimeLocalFrobenius_eq_virtual t]
  rfl

theorem virtualMultiplier_trait :
    virtualMultiplier (e₀ * m) u₀ = t.traitFrobeniusMultiplier := by
  have hq : p ^ e₀ = residueCardinality v.1 := by
    calc
      _ = ringChar k₀ ^ e₀ := congrArg (fun q => q ^ e₀) (FixedTuple.traitResidueRingChar (v := v)).symm
      _ = Nat.card k₀ := (FiniteField.card_eq_ringChar_pow_frobeniusExponent k₀).symm
      _ = _ := placeResidueField_card _
  apply Units.ext
  change (p : ℚ) ^ (e₀ * m) * _ = (residueCardinality v.1 : ℚ) ^ m * _
  rw [pow_mul, ← Nat.cast_pow, hq]

/-- The rational polarized object of a trait fixed tuple. -/
def virtualDatumOfFixedTuple (hm : 0 < m) : VirtualDatum C P v (e₀ * m) where
  toVirtualTwist := traitVirtualTwist t hm
  dimension := (X₀).dimension
  action := (X₀).rationalAction
  commute a := by rw [traitVirtualTwist_frobenius]; exact t.traitFrobenius_commute a
  dualWitness := (X₀).dualWitness
  polarization := homPToHom0 p _ _ (X₀).polarization
  isPolarization := by
    let z := (X₀).polarizationNumerator
    exact ⟨z.denominator, z.numerator, z.denominator_pos, z.isPolarization, z.rational_eq⟩
  rosati a := (X₀).rationalAction_involutionCompatible a
  scalar := u₀
  polarized := by
    have he := congrArg (fun x : End0 (X₀).abelian => x.asHom) (traitVirtualTwist_frobenius t hm)
    change (traitVirtualTwist t hm).frobeniusIso.hom = t.traitFrobeniusIso.hom at he
    rw [he, virtualMultiplier_trait]
    exact t.traitFrobenius_polarization

end Langlands.Shimura.PEL.KottwitzPointCount
