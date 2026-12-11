import Langlands.AbelianScheme.PolarizedFiniteLevel.RationalDualWitnessPullback
import Langlands.AbelianScheme.RelativeFrobeniusPolarization
import Langlands.Shimura.PEL.HarrisKottwitzGenericPolarizedIso
import Langlands.Shimura.PEL.HarrisKottwitzTraitVirtualFrobenius

/-! # The polarization multiplier at a Harris trait fixed point -/

open CategoryTheory AlgebraicGeometry IsLocalRing NumberField
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.Cohomology.EtaleSmoothProperInertia Langlands.GaloisRepresentation
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.PrimeLocalIntegers
open Langlands.Shimura.PEL Langlands.Shimura.PEL.KottwitzPointCount
open Langlands.Shimura.PEL.HarrisKottwitz Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple.IntegralRepresentation

open private traitFrobenius_eq_iterate traitResidueChar from
  Langlands.Shimura.PEL.HarrisKottwitzTraitVirtualFrobenius

variable {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
    {L : Type} [Field L] [NumberField L] [IsCMField L] [Algebra.IsQuadraticExtension ℚ L]
    {j : L →+* K} {τ₀ : L →+* ℂ}
    {C : HarrisSignatureCharts D.toSecondKindInvolution n (harrisCMSection E j τ₀)}
    {p : ℕ} [Fact p.Prime] {Dat : HarrisKottwitzPrimeLocalDatum D C p}
    {P : Prerequisites.{0}}
    {h : RationalProfiniteIntegerAdeleComparison}
    {hAway : PrimeToRationalProfiniteIntegerAdeleComparison h p}
    {compatibility : RelativeFiniteWeilTransitionStatement.{0}}
    {U W : TameLevel D p}
    {v : FinitePlacesAbove K (rationalPrimePlace p)}

namespace FixedTuple

variable {RW : IntegralRepresentation Dat P hAway compatibility W} {a b : W ⟶ U} {m : ℕ}
    {y : traitGeometricBase v ⟶ RW.scheme}
    (t : FixedTuple RW a b (traitGeometricFrobenius v m) y)

local notation "k" => ResidueField (CMIntegralTraitRing v.1)
local notation "T" => Spec (.of (LocalResidueClosure v.1))
local notation "σ" => (traitGeometricFrobenius v m).hom.left
local notation "X₀" => t.representative.tuple
local notation "B₀" => (X₀).abelian
local notation "W₀" => (X₀).dualWitness
local notation "W₁" => (W₀).pullback P σ
local notation "λ₀" => homPToHom0 p B₀ ((W₀).dual P) (X₀).polarization
local notation "λ₁" =>
  homPToHom0 p ((baseChange σ).obj B₀) ((W₁).dual P)
    ((W₀).pullbackPMap P p σ W₁ (X₀).polarization)
local notation "q" => (residueCardinality v.1 : ℚ) ^ m

local instance : QuasiSeparatedSpace (traitGeometricBase v).obj.left :=
  inferInstanceAs (QuasiSeparatedSpace T)

local instance : IsLocallyNoetherian (traitGeometricBase v).obj.left :=
  inferInstanceAs (IsLocallyNoetherian T)

/-- The multiplier of virtual Frobenius, expressed as the residue cardinality power
times the prime-local unit from the translated tuple isomorphism. -/
def traitFrobeniusMultiplier : ℚˣ :=
  Units.mk0 q (pow_ne_zero _ (by
    have hc : 0 < residueCardinality v.1 := by
      rw [← placeResidueField_card]
      exact Nat.card_pos
    exact_mod_cast hc.ne')) *
  Units.map (toRat p).toMonoidHom t.virtualIso.tupleIso.scalar

private theorem traitRelativeFrobenius_rationalPullback :
    (W₀).rationalPullback P W₁ (homToHom0 t.traitRelativeFrobenius) λ₁ = q • λ₀ := by
  obtain ⟨_, d, μ, hd, hμ, _, hden⟩ := (X₀).isPolarization
  have hd0 : (d : ℚ) ≠ 0 := by
    exact_mod_cast ne_zero_of_coprime p hd
  have h₀ := congrArg (homPToHom0 p B₀ ((W₀).dual P)) hden
  rw [homPToHom0_smul, homPToHom0_homToHomP, map_natCast] at h₀
  have hmap : (W₀).pullbackPMap P p σ W₁ (homToHomP p μ) =
      homToHomP p ((W₀).pullbackMap P σ W₁ μ) :=
    (W₀).pullbackPMap_tmul P p σ W₁ (1 : PrimeLocalIntegers p) μ
  have hden' := congrArg ((W₀).pullbackPMap P p σ W₁) hden
  rw [map_smul, hmap] at hden'
  have h₁ := congrArg (homPToHom0 p ((baseChange σ).obj B₀) ((W₁).dual P)) hden'
  rw [homPToHom0_smul, homPToHom0_homToHomP, map_natCast] at h₁
  have hpol := (W₀).relativeFrobenius_pullbackMap P (FiniteField.ringChar_prime k)
    (Scheme.isOfCharacteristic_Spec (traitResidueChar (v := v)))
    (FiniteField.frobeniusExponent k * m) (traitFrobenius_eq_iterate m) W₁ hμ
  have hpol' : t.traitRelativeFrobenius ≫ (W₀).pullbackMap P σ W₁ μ ≫
      (W₀).map P W₁ t.traitRelativeFrobenius =
      (ringChar k ^ (FiniteField.frobeniusExponent k * m)) • μ := hpol
  have hq : ringChar k ^ (FiniteField.frobeniusExponent k * m) = residueCardinality v.1 ^ m := by
    rw [pow_mul, ← FiniteField.card_eq_ringChar_pow_frobeniusExponent, placeResidueField_card]
  have hr := congrArg (homToHom0 (A := B₀) (B := (W₀).dual P)) hpol'
  rw [map_nsmul, hq] at hr
  have hscaled :
      (d : ℚ) • (W₀).rationalPullback P W₁ (homToHom0 t.traitRelativeFrobenius) λ₁ =
        (d : ℚ) • (q • λ₀) := by
    rw [← DualWitness.rationalPullback_smul, h₁]
    simp only [DualWitness.rationalPullback, DualWitness.rationalMap_ofHom, comp0_homToHom0,
      Category.assoc, hr, ← Nat.cast_smul_eq_nsmul ℚ, Nat.cast_pow, ← h₀,
      smul_comm q (d : ℚ)]
  simpa only [smul_smul, ← mul_assoc, inv_mul_cancel₀ hd0, one_mul, one_smul] using
    congrArg (fun z : Hom0 B₀ ((W₀).dual P) => (d : ℚ)⁻¹ • z) hscaled

/-- Virtual Frobenius acts by the stated scalar on the rationalized polarization. -/
theorem traitFrobenius_polarization :
    (W₀).rationalPullback P W₀ t.traitFrobeniusIso.hom λ₀ =
      (t.traitFrobeniusMultiplier : ℚ) • λ₀ := by
  let e := t.virtualIso.tupleIso
  have heP : (W₁).pullbackP P p W₀ e.iso.hom (X₀).polarization =
      (e.scalar : PrimeLocalIntegers p) • (W₀).pullbackPMap P p σ W₁ (X₀).polarization :=
    e.polarization_eq
  have he := congrArg (homPToHom0 p ((baseChange σ).obj B₀) ((W₁).dual P)) heP
  rw [DualWitness.homPToHom0_pullbackP, homPToHom0_smul] at he
  have he' : (W₁).rationalPullback P W₀ (homPToHom0 p _ _ e.iso.hom) λ₀ =
      toRat p (e.scalar : PrimeLocalIntegers p) • λ₁ := he
  rw [t.traitFrobeniusIso_hom, DualWitness.rationalPullback_comp, he',
    DualWitness.rationalPullback_smul, t.traitRelativeFrobenius_rationalPullback, smul_smul]
  change (toRat p (e.scalar : PrimeLocalIntegers p) * q) • λ₀ =
    (q * toRat p (e.scalar : PrimeLocalIntegers p)) • λ₀
  rw [mul_comm q]

end FixedTuple

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple.IntegralRepresentation
