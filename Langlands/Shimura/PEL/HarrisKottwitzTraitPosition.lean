import Langlands.Shimura.PEL.HarrisKottwitzTuplePosition
import Langlands.Shimura.PEL.HarrisKottwitzTraitFrame
import Langlands.Shimura.PEL.HarrisKottwitzTraitCMTriple

/-! # The test-field frame of a trait fixed point -/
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

open KottwitzDual
open scoped KottwitzLocal
private local instance (Z : PadicField.{0} p) : CharZero Z.Carrier :=
  Algebra.charZero_of_charZero (Padic p) Z.Carrier
variable [Module.Finite ℚ A]
    {c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n}
    {θ : ℂ →+* PadicAlgCl p}
    (d : VirtualDieudonne.FiniteSource p (LocalResidueClosure v.1)) (w : d.D.CoherentDual)
    (hm : 0 < m) (hv : v = harrisPlace p θ C.distinguishedEmbedding)
    (Kp : PrimeLocalHyperspecialLevel D C p Dat)

/-- Use a field whose degree agrees with the geometric period. -/
def traitPeriodFrame (Z : FrobeniusExtension.{0} p r) (hr : r = e₀ * m)
    (B : GeometricChart c θ) (hu : IsUnramifiedAt (rationalPrimePlace p) K) :
    TupleFrame (traitTuple t) (d.withDual w) Z t.traitFrobenius (coefficient_fixed (k := κ) Z) := by
  subst r
  exact traitTupleFrame t Z d w hm B hv hu Kp

variable (T : TestDatum.{0, 0, 0, 0} c θ C.hodgeFunction
    (inertiaDegree v * m / localDegree p θ C.hodgeFunction))

/-- The integral period frame over the field of the given local test. -/
abbrev traitTestFrame :=
  traitPeriodFrame t d w hm hv Kp T.extension (traitCMTriple_period (C := C) (m := m) c T hv)
    T.geometric T.cmUnramified

local notation "O" => virtualIntegers T.extension
local notation "J" => T.extension.field.Carrier
local notation "F₀" => FractionRing (WittVector p κ)
local notation "ι" => VirtualWitt.unramified T.extension κ

/-- The framed operator lies in a twisted translate of the test support. -/
theorem traitTestFrame_supported (he : c.level = Kp.level.subgroup) :
    HasHodgeTranslate T (traitTestFrame t d w hm hv Kp T).point := by
  classical
  let : Algebra O F₀ := Algebra.compHom F₀ (algebraMap O J)
  let : IsScalarTower O J F₀ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let : Algebra (PrimeLocalIntegers p) κ := ((traitReduction v).comp
    (algebraMap (PrimeLocalIntegers p) (PrimeLocalRingOfIntegers K p))).toAlgebra
  let r := (exists_traitReduction v θ C.distinguishedEmbedding hv).choose
  have hf := (exists_traitReduction v θ C.distinguishedEmbedding hv).choose_spec
  have h := (traitVirtualTwist t hm).exists_periodBasis d (Module.finBasis _ _)
  let b := h.choose
  have hb : (traitVirtualTwist t hm).PeriodBasis d b := h.choose_spec
  unfold VirtualTwist.PeriodBasis at hb
  rw [traitVirtualTwist_frobenius] at hb
  refine TupleFrame.hodgeTranslate T (traitTestFrame t d w hm hv Kp T) Kp he r b
    (coefficient_descent T.extension) (periodInteger_iff T.extension (ι).embedding (ι).scalars) ?_ hf
  rw [traitCMTriple_period (C := C) (m := m) c T hv]
  exact hb

end CrystalPeriod
end Langlands.Shimura.PEL.KottwitzPointCount
