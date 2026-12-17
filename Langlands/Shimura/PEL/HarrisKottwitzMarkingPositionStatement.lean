import Langlands.Shimura.PEL.HarrisKottwitzFibreAtP
import Langlands.Shimura.PEL.HarrisKottwitzMarkingShift

/-! # The signature at the shift of a given crystalline marking -/
open CategoryTheory AlgebraicGeometry IsLocalRing NumberField
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.Cohomology.EtaleSmoothProperInertia Langlands.GaloisRepresentation
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.PrimeLocalIntegers
open Langlands.Shimura.PEL.HarrisKottwitz Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.PEL.KottwitzPointCount.CrystalPeriod

open CentralSimpleUnitaryData

open HarrisKottwitzPrimeLocalTuple HarrisKottwitzPrimeLocalTuple.IntegralRepresentation
open KottwitzLocal KottwitzUnramified KottwitzDual VirtualDatum
open scoped KottwitzLocal

private local instance {p : ℕ} [Fact p.Prime] (Z : PadicField.{0} p) : CharZero Z.Carrier :=
  Algebra.charZero_of_charZero (Padic p) Z.Carrier

/-- Every integral frame for the fixed tuple over the given Witt embedding has
Harris multiplicities at the shift determined by that embedding. -/
def MarkingPositionStatement : Prop :=
  ∀ {E K A : Type}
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
    {v : FinitePlacesAbove K (rationalPrimePlace p)}
    {Dat : HarrisKottwitzPrimeLocalDatum D C p}
    {h : RationalProfiniteIntegerAdeleComparison}
    {hAway : PrimeToRationalProfiniteIntegerAdeleComparison h p}
    {compatibility : RelativeFiniteWeilTransitionStatement.{0}}
    {U W : TameLevel D p}
    {RW : IntegralRepresentation Dat P hAway compatibility W} {a b : W ⟶ U} {m : ℕ}
    {y : traitGeometricBase v ⟶ RW.scheme}
    (t : FixedTuple RW a b (traitGeometricFrobenius v m) y)
    [Module.Finite ℚ A]
    (c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n)
    {θ : ℂ →+* PadicAlgCl p}
    (T : TestDatum.{0, 0, 0, 0} c θ C.hodgeFunction
      (inertiaDegree v * m / localDegree p θ C.hodgeFunction))
    (_hm : 0 < m) (hv : v = harrisPlace p θ C.distinguishedEmbedding)
    (Kp : PrimeLocalHyperspecialLevel D C p Dat)
    (_he : c.level = Kp.level.subgroup)
    (Z₀ : VirtualDatum C P v (FiniteField.frobeniusExponent (ResidueField (CMIntegralTraitRing v.1)) * m))
    {δ : T.ExtensionPoints} (crystal : CrystalComparison T.extension Z₀ (fixedPointDieudonne v) δ),
    let Δ := fixedPointDieudonne v
    letI := Δ.charP
    letI := Δ.perfect
    letI := crystal.ι.toAlgebra
    ∀ B : TupleFrame (traitTuple t) Δ T.extension t.traitFrobenius
      (fun a => (crystal.fixed _).mp ⟨a, rfl⟩),
    ∃ pos : BinaryPosition T ((T.twist)^[markingShift c T hv Z₀ Δ crystal] B.point),
      ∀ j, pos.count j = C.hodgeFunction j

end Langlands.Shimura.PEL.KottwitzPointCount.CrystalPeriod
