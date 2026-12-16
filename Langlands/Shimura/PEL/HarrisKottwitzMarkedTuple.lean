import Langlands.Shimura.PEL.HarrisKottwitzMarkedTupleStatement
import Langlands.Shimura.PEL.HarrisKottwitzShiftedTestProof
import Langlands.Shimura.PEL.HarrisKottwitzVirtualComparisonOperators
import Langlands.Shimura.PEL.HarrisKottwitzVirtualWeilTower
import Langlands.Shimura.PEL.HarrisKottwitzCrystalPolarizationLift
import Langlands.Shimura.PEL.HarrisKottwitzVirtualTwistOfPeriodProof
import Langlands.AbelianScheme.PolarizedFiniteLevel.QuasiSeparatedDualWitness
import Langlands.AbelianScheme.PolarizedFiniteLevel.RationalIsoPolarizationPullbackProof
import Langlands.AbelianScheme.DieudonneLatticeRealizationProof

/-! # Integral prime-local tuples with rational markings -/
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

private local instance : CharP κ p := FixedTuple.traitGeometricResidueChar (v := v)
private local instance : IsAlgClosed κ := by
  let := placeClosedResidueAlgebra v.1
  let := placeClosedResidue_isAlgClosure v.1
  exact IsAlgClosure.isAlgClosed (ResidueField (CMIntegralTraitRing v.1))
private local instance (J : PadicField.{0} p) : CharZero J.Carrier :=
  Algebra.charZero_of_charZero (Padic p) J.Carrier

namespace VirtualDatum.CrystalFrame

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

omit [IsCMField K] [Module.Finite ℚ A] in
include hl hv in
private theorem nonempty_markedTwist :
    Nonempty (MarkedTwist v m a.source (π)) := by
  let u := (a.iso.trans Z₀.frobeniusIso).trans a.iso.symm
  have hu : u.hom = (π).asHom := by
    change (a.iso.hom ≫ Z₀.frobeniusIso.hom) ≫ a.iso.inv = _
    rw [Category.assoc]
    rfl
  have hp := a.transport_period (l) Z₀.frobenius.asHom (π).asHom
    (rationalEndConj_intertwine_inv a.iso Z₀.frobenius) hl.period
  have hp' := VirtualDieudonne.virtualTwistOfPeriodImage p κ d a.source (r) Z₀.period_pos φ hc hφ u
  rw [hu] at hp'
  have hper := traitCMTriple_period (C := C) (m := m) c T hv
  have hiter : (M).rationalFrobenius^[r] = (M).rationalFrobenius^[l] :=
    congrArg (fun j : ℕ => (M).rationalFrobenius^[j]) hper.symm
  obtain ⟨t, h⟩ := hp' (by rw [← hiter] at hp; exact hp)
  exact ⟨t, End.ext h⟩

omit [IsCMField K] [Module.Finite ℚ A] in
private theorem markedPolarization (Y : DualWitness a.source) :
    ∃ μ : HomP p a.source (Y.dual P), Y.IsPrimeToPPolarization P p μ ∧
      homPToHom0 p _ _ μ = Y.rationalPullback P Z₀.dualWitness a.iso.hom e.normalized := by
  let i := weilTowerIso P Y (Δ)
  have hi := isWeilDual_weilTowerIso P Y (Δ)
  have hpol := rationalIsoPolarizationPullback κ P a.source Z₀.abelian Y Z₀.dualWitness a.iso
    e.normalized (e.normalized_polarization Z₀.isPolarization)
  exact crystalPolarizationLift p κ P a.source Y (Δ) i _ hpol
    (a.transport_perfect Z₀.dualWitness Y e.i i e.weilDual hi e.normalized
      (e.normalized_perfect Dat Z₀.isPolarization))

include he hl in
/-- Realize a stable crystal with the prescribed shifted signature and retain
its entire integral lattice under the contravariant inverse marking. -/
private theorem exists_markedTuple
    (H : ShiftedSignature T δ (markingShift c T hv Z₀ (Δ) e)) :
    ∃ x : MarkedTuple v m Dat Z₀, Set.range (fun z :
        ((Δ).realization.obj (x.tuple.abelian.pDivisibleGroup p)).X =>
        (Δ).pull p κ Z₀.abelian x.tuple.abelian x.iso.inv (1 ⊗ₜ[W] z)) =
          (e.lattice Dat : Set _) := by
  obtain ⟨b⟩ := IntegralMarking.nonempty_of_stable (Δ) Z₀.abelian dieudonneLatticeRealization
    _ hl.full hl.frobenius hl.verschiebung
  obtain ⟨t⟩ := nonempty_markedTwist T hv d w Z₀ e b hl
  let Y := DualWitness.ofQuasiSeparated b.source
  obtain ⟨μ, hμ, hpol⟩ := markedPolarization T d w Z₀ e b Y
  have hproj : b.source.IsLocallyHProjective := by
    obtain ⟨_, _, ν, _, hν, _⟩ := hμ
    exact Y.isLocallyHProjective P ν hν
  have hdim : HarrisTaylor.PrescribedRelativeDimension E b.source n :=
    (rationalIsoRelativeDimension _ _ _ b.iso _).mpr Z₀.dimension
  let X : HarrisKottwitzPrimeLocalTuple Dat P (traitGeometricBase v).obj.hom :=
    ⟨b.source, hproj, hdim, Y, μ, hμ, e.markedAction Dat b hl,
      e.markedAction_rosati Dat b hl Y μ hpol Z₀.rosati,
      markedDeterminant T hv Kp he d w Z₀ e b hl t H⟩
  let q := (rationalScale e.scale).q
  refine ⟨⟨X, b.iso, q, t, ?_, ?_⟩, b.integral⟩
  · exact (X.rationalAction_unique _ (fun z => (e.markedAction_rational Dat b hl z).symm)).symm
  · change Y.rationalPullback P Z₀.dualWitness b.iso.hom Z₀.polarization =
      (q : ℚ) • homPToHom0 p _ _ μ
    rw [hpol, normalized, DualWitness.rationalPullback_smul, smul_smul, Units.mul_inv, one_smul]

end VirtualDatum.CrystalFrame

open VirtualDatum.CrystalFrame

/-- Realization with the shifted crystalline coordinate in the original frame. -/
theorem markedTupleRealization : MarkedTupleRealizationStatement := by
  intro E K A _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ n D L _ _ _ _ _ τ₀ C p _ P _ _ v m c θ T hv
    Dat Kp he d w Z₀ δ e y hy
  let s := markingShift c T hv Z₀ (d.withDual w) e
  let z := (markingBack c T δ)^[s] y
  let δ' := z⁻¹ * δ * T.twist z
  have hs : ∃ k l : T.extensionSubgroup, (T.twist)^[s] δ' = k.val * T.representative * l.val := by
    change ∃ k l : T.extensionSubgroup, (T.twist)^[s] (z⁻¹ * δ * T.twist z) = k.val * T.representative * l.val
    rw [show (T.twist)^[s] (z⁻¹ * δ * T.twist z) = y⁻¹ * δ * T.twist y from
      twist_iterate_markingBack c T δ y s]
    exact hy
  obtain ⟨-, hb, ⟨B, hB⟩, hinc⟩ := shiftedTest T δ' s Kp he hs
  let e' : CrystalComparison T.extension Z₀ (d.withDual w) δ' := e.rebase z
  have hl := e'.lattice_stability Dat Z₀.isPolarization
    (VirtualWitt.pull_bijective (d.withDual w) Z₀.frobeniusIso).surjective hinc
  obtain ⟨x, hx⟩ := exists_markedTuple T hv Kp he d w Z₀ e' hl ⟨hb, B, hB⟩
  let a : IntegralMarking (d.withDual w) Z₀.abelian (e'.lattice Dat) :=
    ⟨x.tuple.abelian, x.iso, hx⟩
  exact ⟨x, fun u => (a.functional_iff (e.η u)).trans (e.rebase_recover z Dat Z₀.isPolarization u)⟩

end Langlands.Shimura.PEL.KottwitzPointCount
