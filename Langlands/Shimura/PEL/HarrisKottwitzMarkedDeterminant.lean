import Langlands.Shimura.PEL.HarrisKottwitzIntegralAction
import Langlands.Shimura.PEL.HarrisKottwitzMarkedPeriod
import Langlands.Shimura.PEL.HarrisKottwitzShiftedDeterminant
import Langlands.Shimura.PEL.HarrisKottwitzMarkingShift
import Langlands.Shimura.PEL.HarrisKottwitzTraitPosition
import Langlands.AbelianScheme.RationalIsoRelativeDimensionProof

/-! # The determinant of the order action on the source of a marking -/

open CategoryTheory AlgebraicGeometry IsLocalRing NumberField
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.Cohomology.EtaleSmoothProperInertia Langlands.GaloisRepresentation
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.PrimeLocalIntegers
open Langlands.Shimura.PEL.HarrisKottwitz Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.PEL.KottwitzPointCount

open CentralSimpleUnitaryData

open Langlands.GroupScheme.Cartier Langlands.GroupScheme.Cartier.FiniteDual
open HarrisKottwitzPrimeLocalTuple.IntegralRepresentation KottwitzLocal
open scoped TensorProduct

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

open HarrisKottwitzPrimeLocalTuple
open KottwitzGlobal KottwitzDual KottwitzUnramified CrystalPeriod VirtualDatum
open scoped KottwitzLocal
open private FixedTuple.traitGeometricResidueChar FixedTuple.traitGeometricSpectrumChar
  FixedTuple.traitFrobenius_eq_prime_iterate from
  Langlands.Shimura.PEL.HarrisKottwitzTraitVirtualGenuineFrobenius

set_option maxRecDepth 5000
set_option maxHeartbeats 6000000

variable {v : FinitePlacesAbove K (rationalPrimePlace p)} {m : ℕ}
local notation "κ" => LocalResidueClosure v.1
local notation "Sκ" => Spec (CommRingCat.of κ)
local notation "r" => FiniteField.frobeniusExponent (ResidueField (CMIntegralTraitRing v.1)) * m
local notation "φ" => (traitGeometricFrobenius v m).hom.left
local notation "hc" => FixedTuple.traitGeometricSpectrumChar (v := v)
local notation "hφ" => FixedTuple.traitFrobenius_eq_prime_iterate (v := v) m

variable (v m) in
/-- A prime-local identification of the arithmetic twist inducing a given
rational Frobenius. -/
structure MarkedTwist (B : AbelianScheme Sκ) (u : End0 B) where
  twist : (CoefficientExtension.of ((baseChange φ).obj B) : PrimeToPCategory p Sκ) ≅
    CoefficientExtension.of B
  rational : endPToEnd0 p B (virtualFrobeniusP φ hc (r) hφ twist) = u

namespace VirtualDatum.CrystalFrame

private local instance : CharP κ p := FixedTuple.traitGeometricResidueChar (v := v)
private local instance : IsAlgClosed κ := by
  let := placeClosedResidueAlgebra v.1
  let := placeClosedResidue_isAlgClosure v.1
  exact IsAlgClosure.isAlgClosed (ResidueField (CMIntegralTraitRing v.1))
private local instance (J : PadicField.{0} p) : CharZero J.Carrier :=
  Algebra.charZero_of_charZero (Padic p) J.Carrier

variable [IsCMField K] [Module.Finite ℚ A] {c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n}
    {θ : ℂ →+* PadicAlgCl p}
    (T : TestDatum.{0, 0, 0, 0} c θ C.hodgeFunction
      (inertiaDegree v * m / localDegree p θ C.hodgeFunction))
    (hv : v = harrisPlace p θ C.distinguishedEmbedding)
    {Dat : HarrisKottwitzPrimeLocalDatum D C p}
    (Kp : PrimeLocalHyperspecialLevel D C p Dat) (he : c.level = Kp.level.subgroup)
    (d : VirtualDieudonne.FiniteSource p (LocalResidueClosure v.1)) (w : d.D.CoherentDual)
    (Z₀ : VirtualDatum C P v (FiniteField.frobeniusExponent (ResidueField (CMIntegralTraitRing v.1)) * m))
    {δ : T.ExtensionPoints} (e : CrystalComparison T.extension Z₀ (d.withDual w) δ)
    (a : IntegralMarking (d.withDual w) Z₀.abelian (e.lattice Dat))
    (hl : e.LatticeStability Dat)
local notation "Δ" => d.withDual w
local notation "J" => T.extension.field.Carrier
local notation "O" => virtualIntegers T.extension
local notation "W" => WittVector p κ
local notation "QW" => FractionRing W
local notation "σ" => WittVector.FractionRing.frobenius p κ
local notation "l" => localDegree p θ C.hodgeFunction * (inertiaDegree v * m / localDegree p θ C.hodgeFunction)
local notation "π" => rationalEndConj a.iso Z₀.frobenius
local notation "M" => (Δ).realization.obj (a.source.pDivisibleGroup p)

include he in
/-- Given the arithmetic identification, the signature on the shifted point
implies the determinant condition for the marked action. -/
theorem markedDeterminant (t : MarkedTwist v m a.source (π))
    (H : ShiftedSignature T δ (markingShift c T hv Z₀ (Δ) e)) :
    Dat.DeterminantCondition (traitGeometricBase v).obj.hom a.source (e.markedAction Dat a hl) := by
  classical
  let X : VirtualTwist v (r) := ⟨Z₀.period_pos, a.source, φ, hφ, t.twist⟩
  have hX : X.frobenius = π := X.rational_frobeniusP.symm.trans t.rational
  obtain ⟨b, hb⟩ := X.exists_periodBasis d (Module.finBasis _ _)
  unfold VirtualTwist.PeriodBasis at hb
  rw [hX] at hb
  have hb' : ∀ i, (M).rationalFrobenius^[l] (b.baseChange QW i) =
      (Δ).pull p κ a.source a.source (π).asHom (b.baseChange QW i) := by
    intro i
    exact (congrArg (fun j : ℕ => (M).rationalFrobenius^[j] (b.baseChange QW i))
      (traitCMTriple_period (C := C) (m := m) c T hv)).trans (hb i)
  let := e.ι.toAlgebra
  let : Algebra O QW := Algebra.compHom QW (algebraMap O J)
  let : IsScalarTower O J QW := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let : Algebra (PrimeLocalIntegers p) κ := ((traitReduction v).comp
    (algebraMap (PrimeLocalIntegers p) (PrimeLocalRingOfIntegers K p))).toAlgebra
  have hJ : ∀ z : J, (σ)^[l] (algebraMap J QW z) = algebraMap J QW z := fun z =>
    (e.fixed _).mp ⟨z, rfl⟩
  have hfix : ∀ z : QW, (σ)^[l] z = z → ∃ a : J, algebraMap J QW a = z := fun z =>
    (e.fixed z).mpr
  have hdim : HarrisTaylor.PrescribedRelativeDimension E a.source n :=
    (rationalIsoRelativeDimension _ _ _ a.iso _).mpr Z₀.dimension
  let B := e.orderPeriod Dat a (π) hJ rfl rfl b hfix hb' hdim Z₀.isPolarization
    (e.markedAction Dat a hl) (e.markedAction_rational Dat a hl)
  let R := exists_traitReduction v θ C.distinguishedEmbedding hv
  rw [traitReduction_spec]
  exact OrderPeriod.determinant_of_shift T B Kp he R.choose b hdim hfix
    (periodInteger_iff T.extension e.ι e.scalars) hb' R.choose_spec _
    (markingShift_spec c T hv Z₀ (Δ) e) H

end VirtualDatum.CrystalFrame
end Langlands.Shimura.PEL.KottwitzPointCount
