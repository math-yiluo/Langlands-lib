import Langlands.AbelianScheme.VirtualFrobeniusFiniteModel
import Langlands.Shimura.PEL.HarrisKottwitzTraitVirtualFrobenius
import Langlands.Shimura.PEL.HarrisKottwitzLefschetzResidueFields

/-! # A genuine Frobenius power for the virtual tuple over a Harris trait -/

open CategoryTheory AlgebraicGeometry IsLocalRing NumberField
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.Cohomology.EtaleSmoothProperInertia Langlands.GaloisRepresentation
open Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.Shimura.PEL Langlands.Shimura.PEL.KottwitzPointCount
open Langlands.Shimura.PEL.HarrisKottwitz Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple.IntegralRepresentation.FixedTuple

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

local notation "k₀" => ResidueField (CMIntegralTraitRing v.1)
local notation "κ" => LocalResidueClosure v.1
local notation "Sκ" => Spec (CommRingCat.of κ)
local notation "e" => FiniteField.frobeniusExponent k₀

omit [IsTotallyComplex K] in
private theorem traitResidueRingChar :
    ringChar k₀ = p := by
  let _ := v.2
  exact (placeResidueField_ringChar v.1).trans
    ((residueCharacteristic_eq_of_liesOver (rationalPrimePlace p) v.1).trans
      (residueCharacteristic_eq_of_natCast_mem Fact.out (natCast_mem_rationalPrimePlace p)))

omit [IsTotallyComplex K] in
private theorem traitGeometricResidueChar : CharP κ p := by
  let _ : CharP k₀ p := Eq.mp (congrArg (CharP k₀) (traitResidueRingChar (v := v)))
    (ringChar.charP k₀)
  exact (localGeometricResidueMap v.1).charP_iff (localGeometricResidueMap v.1).injective p |>.mp
    inferInstance

omit [IsTotallyComplex K] in
private theorem traitGeometricSpectrumChar : (p : Γ(Sκ, ⊤)) = 0 := by
  let _ := traitGeometricResidueChar (v := v)
  exact Scheme.isOfCharacteristic_Spec (CharP.cast_eq_zero κ p)

omit [IsTotallyComplex K] in
private theorem traitFrobenius_eq_prime_iterate (m : ℕ) :
    (traitGeometricFrobenius v m).hom.left =
      (Sκ).iterateFrobenius Fact.out (traitGeometricSpectrumChar (v := v)) (e * m) := by
  let _ := traitGeometricResidueChar (v := v)
  have hc : (p : κ) = 0 := CharP.cast_eq_zero κ p
  rw [Scheme.iterateFrobenius_Spec _ _ hc]
  have hr : iterateFrobeniusOfPrime (CommRingCat.of κ) Fact.out hc
      (e * m) = (traitResidueFrobenius v m).toRingHom := by
    apply RingHom.ext
    intro x
    rw [iterateFrobeniusOfPrime_apply]
    change x ^ (p ^ (e * m)) = traitResidueFrobenius v m x
    have hq : p ^ e = residueCardinality v.1 := by
      calc
        _ = ringChar k₀ ^ e := congrArg (fun q => q ^ e) (traitResidueRingChar (v := v)).symm
        _ = Nat.card k₀ := (FiniteField.card_eq_ringChar_pow_frobeniusExponent k₀).symm
        _ = _ := placeResidueField_card _
    rw [traitResidueFrobenius_apply, pow_mul, hq]
  rw [hr]
  rfl

private theorem relativeFrobenius_congr_prime
    {X : Scheme} {V : AbelianScheme X} {φ : X ⟶ X} {p₁ p₂ r : ℕ} (h : p₁ = p₂)
    {hp₁ : p₁.Prime} {hp₂ : p₂.Prime}
    {hc₁ : (p₁ : Γ(X, ⊤)) = 0} {hc₂ : (p₂ : Γ(X, ⊤)) = 0}
    {h₁ : φ = X.iterateFrobenius hp₁ hc₁ r} {h₂ : φ = X.iterateFrobenius hp₂ hc₂ r} :
    relativeFrobenius hp₁ hc₁ r h₁ V = relativeFrobenius hp₂ hc₂ r h₂ V := by
  subst p₂
  rfl

variable {RW : IntegralRepresentation Dat P hAway compatibility W} {a b : W ⟶ U} {m : ℕ}
    {y : traitGeometricBase v ⟶ RW.scheme}
    (t : FixedTuple RW a b (traitGeometricFrobenius v m) y)

local notation "B₀" => t.representative.tuple.abelian
local notation "σ" => (traitGeometricFrobenius v m).hom.left
local notation "τ" => t.virtualIso.tupleIso.iso
local notation "baseMap" K:max F:max => Spec.map (CommRingCat.ofHom (algebraMap K F))
local notation "incl" => CoefficientExtension.inclusion (PrimeLocalIntegers p)

/-- The virtual Frobenius of a fixed tuple as a prime-local endomorphism. -/
def traitPrimeLocalFrobenius : EndP p B₀ :=
  End.of (compP p B₀ ((baseChange σ).obj B₀) B₀
    (homToHomP p t.traitRelativeFrobenius) (τ).hom)

theorem endPToEnd0_traitPrimeLocalFrobenius :
    endPToEnd0 p B₀ t.traitPrimeLocalFrobenius = t.traitFrobenius := by
  apply End.ext
  change homPToHom0 p B₀ B₀ (compP p B₀ ((baseChange σ).obj B₀) B₀
      (homToHomP p t.traitRelativeFrobenius) (τ).hom) = t.traitFrobeniusIso.hom
  rw [homPToHom0_compP, homPToHom0_homToHomP, t.traitFrobeniusIso_hom]

private theorem traitPrimeLocalFrobenius_eq_virtual :
    t.traitPrimeLocalFrobenius =
    virtualFrobeniusP σ (traitGeometricSpectrumChar (v := v)) (e * m)
      (traitFrobenius_eq_prime_iterate (v := v) m) (τ) := by
  have hr : t.traitRelativeFrobenius =
      relativeFrobenius Fact.out (traitGeometricSpectrumChar (v := v)) (e * m)
        (traitFrobenius_eq_prime_iterate (v := v) m) B₀ := by
    unfold traitRelativeFrobenius
    exact relativeFrobenius_congr_prime (traitResidueRingChar (v := v))
  unfold traitPrimeLocalFrobenius virtualFrobeniusP
  rw [hr]
  rfl

set_option maxHeartbeats 500000 in
/-- A fixed tuple with positive trait Frobenius exponent has a finite field
model realizing the prime-local comparison to central genuine Frobenius. -/
theorem exists_traitPrimeLocalFrobenius_finiteModel (hm : 0 < m) :
    let _ := placeClosedResidueAlgebra v.1
    ∃ (F : IntermediateField k₀ κ) (hF : Finite F)
      (B : AbelianScheme (Spec (CommRingCat.of F)))
      (i : B₀ ≅ (baseChange (baseMap F κ)).obj B),
      let _ : Finite F := hF
      HasCentralGenuinePowerFactor (p := p) (k := κ) B
        (((incl).mapIso i).conj t.traitPrimeLocalFrobenius) := by
  let _ := placeClosedResidueAlgebra v.1
  let _ := placeClosedResidue_isAlgClosure v.1
  let _ := traitGeometricResidueChar (v := v)
  have he : 0 < e := by
    have hcard := FiniteField.card_eq_ringChar_pow_frobeniusExponent k₀
    by_contra he
    rw [show e = 0 by omega, pow_zero] at hcard
    exact (Finite.one_lt_card (α := k₀)).ne' hcard
  obtain ⟨F, hF, B, i, hi⟩ :=
    exists_virtualFrobeniusP_finiteModel (F := k₀) (k := κ) (p := p) σ
    (traitGeometricSpectrumChar (v := v)) (e * m) (traitFrobenius_eq_prime_iterate (v := v) m)
    B₀ (τ) (Nat.mul_pos he hm)
  let _ : Finite F := hF
  refine ⟨F, hF, B, i, ?_⟩
  rw [traitPrimeLocalFrobenius_eq_virtual t]
  exact hi

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple.IntegralRepresentation.FixedTuple
