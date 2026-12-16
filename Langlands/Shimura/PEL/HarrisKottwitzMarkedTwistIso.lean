import Langlands.Shimura.PEL.HarrisKottwitzMarkedTupleStatement
import Langlands.AbelianScheme.PolarizedFiniteLevel.RationalLiftChangeOfReduction
import Langlands.AbelianScheme.RelativeFrobeniusPolarization

/-! # The arithmetic twist as an isomorphism of prime-local PEL tuples -/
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

namespace MarkedTuple

private local instance : QuasiSeparatedSpace (traitGeometricBase v).obj.left :=
  inferInstanceAs (QuasiSeparatedSpace Sκ)

variable {Dat : HarrisKottwitzPrimeLocalDatum D C p}
    {Z₀ : VirtualDatum C P v (FiniteField.frobeniusExponent (ResidueField (CMIntegralTraitRing v.1)) * m)}
    (x : MarkedTuple v m Dat Z₀)
local notation "hσ" => Over.w (traitGeometricFrobenius v m).hom
local notation "X" => x.tuple
local notation "B" => x.tuple.abelian
local notation "Y" => x.tuple.dualWitness
local notation "B'" => (baseChange φ).obj (B)
local notation "Y'" => (Y).pullback P φ
local notation "μ" => homPToHom0 p (B) ((Y).dual P) x.tuple.polarization
local notation "μ'" => homPToHom0 p (B') ((Y').dual P)
  ((Y).pullbackPMap P p φ (Y') x.tuple.polarization)
local notation "π" => rationalEndConj x.iso Z₀.frobenius
local notation "F" => relativeFrobenius Fact.out hc (r) hφ (B)
local notation "t" => x.twist.twist
local notation "j" => homPToHom0 p (B') (B) (t).hom
local notation "q" => (p : ℚ) ^ (r)

/-- The rational Frobenius induced by the identification. -/
theorem frobenius_eq : comp0 (B) (B') (B) (homToHom0 (F)) (j) = (π).asHom := by
  have h := congrArg CategoryTheory.End.asHom x.twist.rational
  change homPToHom0 p (B) (B) (compP p (B) (B') (B) (homToHomP p (F)) (t).hom) = _ at h
  rwa [homPToHom0_compP, homPToHom0_homToHomP] at h

theorem commutes (a : A) : Commute (π) ((X).rationalAction a) := by
  rw [x.action]
  exact (Z₀.commute a).map (rationalEndConj x.iso)

private theorem twist_intertwines (a : Dat.order) :
    compP p (B') (B') (B) (baseChangeHomP p φ ((X).action a).asHom) (t).hom =
      compP p (B') (B) (B) (t).hom ((X).action a).asHom := by
  let i := (isIsogeny_relativeFrobenius Fact.out (r) hφ (B)).rationalIso (F)
  apply homPToHom0_injective_of_multiplicationIsogeny
  apply (cancel_epi (Z := (rationalization _).obj (B)) i.hom).mp
  dsimp only [i]
  rw [IsIsogeny.rationalIso_hom]
  change comp0 (B) (B') (B) (homToHom0 (F)) _ = comp0 (B) (B') (B) (homToHom0 (F)) _
  have hn := congrArg (homPToHom0 p (B) (B'))
    (relativeFrobenius_naturalityP Fact.out hc (r) hφ p ((X).action a).asHom)
  rw [homPToHom0_compP, homPToHom0_compP, homPToHom0_homToHomP] at hn
  rw [homPToHom0_compP, homPToHom0_compP, ← comp0_assoc, ← hn, comp0_assoc,
    ← comp0_assoc (homToHom0 (F)) (j), x.frobenius_eq]
  have ha := x.commutes (a : A)
  rw [rationalAction_order] at ha
  exact congrArg CategoryTheory.End.asHom ha.eq

theorem polarized :
    (Y).rationalPullback P (Y) (π).asHom (μ) = (virtualMultiplier (r) Z₀.scalar : ℚ) • (μ) := by
  have h := congrArg ((Y).rationalPullback P Z₀.dualWitness x.iso.hom) Z₀.polarized
  rw [← DualWitness.rationalPullback_comp,
    ← rationalEndConj_intertwine x.iso Z₀.frobenius,
    DualWitness.rationalPullback_comp P (Y) (Y) Z₀.dualWitness, x.polarization,
    DualWitness.rationalPullback_smul, DualWitness.rationalPullback_smul, x.polarization,
    smul_comm (↑(virtualMultiplier (r) Z₀.scalar) : ℚ) (↑x.q : ℚ)] at h
  exact smul_right_injective _ x.q.ne_zero h

private theorem relative_pullback :
    (Y).rationalPullback P (Y') (homToHom0 (F)) (μ') = (q) • (μ) := by
  obtain ⟨_, d, ν, hd, hν, _, hden⟩ := (X).isPolarization
  have hd0 : (d : ℚ) ≠ 0 := by exact_mod_cast ne_zero_of_coprime p hd
  have h₀ := congrArg (homPToHom0 p (B) ((Y).dual P)) hden
  rw [homPToHom0_smul, homPToHom0_homToHomP, map_natCast] at h₀
  have hmap : (Y).pullbackPMap P p φ (Y') (homToHomP p ν) =
      homToHomP p ((Y).pullbackMap P φ (Y') ν) :=
    (Y).pullbackPMap_tmul P p φ (Y') (1 : PrimeLocalIntegers p) ν
  have hden' := congrArg ((Y).pullbackPMap P p φ (Y')) hden
  rw [map_smul, hmap] at hden'
  have h₁ := congrArg (homPToHom0 p (B') ((Y').dual P)) hden'
  rw [homPToHom0_smul, homPToHom0_homToHomP, map_natCast] at h₁
  have hf : (F) ≫ (Y).pullbackMap P φ (Y') ν ≫ (Y).map P (Y') (F) = (p ^ (r)) • ν :=
    (Y).relativeFrobenius_pullbackMap P Fact.out hc (r) hφ (Y') hν
  have hr := congrArg (homToHom0 (A := B) («B» := (Y).dual P)) hf
  rw [map_nsmul] at hr
  apply smul_right_injective _ hd0
  dsimp only
  rw [← DualWitness.rationalPullback_smul, h₁]
  simp only [DualWitness.rationalPullback, DualWitness.rationalMap_ofHom, comp0_homToHom0,
    Category.assoc, hr, ← Nat.cast_smul_eq_nsmul ℚ, Nat.cast_pow, ← h₀,
    smul_comm (q) (d : ℚ)]

private theorem twist_polarization :
    (Y').pullbackP P p (Y) (t).hom (X).polarization =
      (Z₀.scalar : PrimeLocalIntegers p) • (Y).pullbackPMap P p φ (Y') (X).polarization := by
  apply homPToHom0_injective_of_multiplicationIsogeny
  rw [DualWitness.homPToHom0_pullbackP, homPToHom0_smul]
  change (Y').rationalPullback P (Y) (j) (μ) = (toRat p Z₀.scalar) • (μ')
  let i := (isIsogeny_relativeFrobenius Fact.out (r) hφ (B)).rationalIso (F)
  apply DualWitness.rationalPullback_injective P (Y) (Y') i
  rw [IsIsogeny.rationalIso_hom, ← DualWitness.rationalPullback_comp, x.frobenius_eq,
    x.polarized, DualWitness.rationalPullback_smul, x.relative_pullback, smul_smul]
  change ((q) * (toRat p Z₀.scalar)) • (μ) = _
  rw [mul_comm]

/-- The prime-local arithmetic identification transports the integral action
and scales the polarization by the prime-local unit in the virtual datum. -/
def twistIso : PrimeToPIso ((X).pullbackOver φ hσ) (X) where
  iso := t
  intertwines := x.twist_intertwines
  scalar := Z₀.scalar
  polarization_eq := x.twist_polarization

end MarkedTuple
end Langlands.Shimura.PEL.KottwitzPointCount
