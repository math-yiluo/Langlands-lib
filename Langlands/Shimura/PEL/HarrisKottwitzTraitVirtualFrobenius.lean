import Langlands.AbelianScheme.ConnectedIsogenyRationalIso
import Langlands.AbelianScheme.RelativeFrobenius
import Langlands.Shimura.PEL.HarrisKottwitzTraitVirtualTuple

/-!
# Frobenius of a virtual tuple at a Harris trait fixed point
-/

open CategoryTheory AlgebraicGeometry IsLocalRing NumberField
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.Cohomology.EtaleSmoothProperInertia Langlands.GaloisRepresentation
open Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.Shimura.PEL Langlands.Shimura.PEL.KottwitzPointCount
open Langlands.Shimura.PEL.HarrisKottwitz Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple.IntegralRepresentation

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

local notation "k" => ResidueField (CMIntegralTraitRing v.1)
local notation "κ" => LocalResidueClosure v.1
local notation "T" => Spec (.of κ)

omit [IsTotallyComplex K] in
private theorem traitResidueChar : (ringChar k : κ) = 0 := by
  rw [← map_natCast (localGeometricResidueMap v.1), ringChar.Nat.cast_ringChar, map_zero]

omit [IsTotallyComplex K] in
private theorem traitFrobenius_eq_iterate (m : ℕ) :
    (traitGeometricFrobenius v m).hom.left =
      (T).iterateFrobenius (FiniteField.ringChar_prime k)
        (Scheme.isOfCharacteristic_Spec (traitResidueChar (v := v)))
        (FiniteField.frobeniusExponent k * m) := by
  have hk := traitResidueChar (v := v)
  rw [Scheme.iterateFrobenius_Spec _ _ hk]
  have hr : iterateFrobeniusOfPrime (CommRingCat.of κ) (FiniteField.ringChar_prime k) hk
      (FiniteField.frobeniusExponent k * m) = (traitResidueFrobenius v m).toRingHom := by
    apply RingHom.ext
    intro x
    rw [iterateFrobeniusOfPrime_apply]
    change x ^ (ringChar k ^ (FiniteField.frobeniusExponent k * m)) = traitResidueFrobenius v m x
    rw [traitResidueFrobenius_apply, pow_mul,
      ← FiniteField.card_eq_ringChar_pow_frobeniusExponent, placeResidueField_card]
  rw [hr]
  rfl

namespace FixedTuple

variable {RW : IntegralRepresentation Dat P hAway compatibility W} {a b : W ⟶ U} {m : ℕ}
    {y : traitGeometricBase v ⟶ RW.scheme}
    (t : FixedTuple RW a b (traitGeometricFrobenius v m) y)

local notation "B₀" => t.representative.tuple.abelian
local notation "S₀" => (traitGeometricBase v).obj.left
local notation "σ" => (traitGeometricFrobenius v m).hom.left
local notation "e" => t.virtualIso.tupleIso

/-- Relative Frobenius to the pullback of the underlying abelian scheme
along the trait Frobenius. -/
def traitRelativeFrobenius : B₀ ⟶ (baseChange σ).obj B₀ :=
  relativeFrobenius (FiniteField.ringChar_prime k)
    (Scheme.isOfCharacteristic_Spec (traitResidueChar (v := v)))
    (FiniteField.frobeniusExponent k * m) (traitFrobenius_eq_iterate m) B₀

theorem isIsogeny_traitRelativeFrobenius : IsIsogeny t.traitRelativeFrobenius :=
  isIsogeny_relativeFrobenius (FiniteField.ringChar_prime k)
    (FiniteField.frobeniusExponent k * m) (traitFrobenius_eq_iterate m) B₀

/-- The virtual Frobenius is relative Frobenius followed by the rationalization
of the prime-to-`p` isomorphism furnished by the two translated levels. -/
def traitFrobeniusIso : Rationalization.of B₀ ≅ Rationalization.of B₀ :=
  (t.isIsogeny_traitRelativeFrobenius.rationalIso t.traitRelativeFrobenius).trans
    ((primeToPRationalization p S₀).mapIso (e).iso)

theorem traitFrobeniusIso_hom :
    t.traitFrobeniusIso.hom = comp0 B₀ ((baseChange σ).obj B₀) B₀
      (homToHom0 t.traitRelativeFrobenius) (homPToHom0 p _ _ (e).iso.hom) :=
  rfl

/-- The virtual Frobenius in the rational endomorphism algebra. -/
abbrev traitFrobenius : End0 B₀ :=
  CategoryTheory.End.of t.traitFrobeniusIso.hom

private theorem traitFrobenius_commute_order (r : Dat.order) :
    Commute t.traitFrobenius (t.representative.tuple.rationalAction (r : A)) := by
  let f : (CoefficientExtension.of B₀ : PrimeToPCategory p S₀) ⟶
      CoefficientExtension.of ((baseChange σ).obj B₀) := homToHomP p t.traitRelativeFrobenius
  let u : (CoefficientExtension.of B₀ : PrimeToPCategory p S₀) ⟶
      CoefficientExtension.of B₀ := (t.representative.tuple.action r).asHom
  let u' : CategoryTheory.End (CoefficientExtension.of ((baseChange σ).obj B₀) :
      PrimeToPCategory p S₀) := (baseChangeEndP p σ B₀) (t.representative.tuple.action r)
  have hn₀ : compP p B₀ B₀ ((baseChange σ).obj B₀) u (homToHomP p t.traitRelativeFrobenius) =
      compP p B₀ ((baseChange σ).obj B₀) ((baseChange σ).obj B₀)
        (homToHomP p t.traitRelativeFrobenius) (baseChangeHomP p σ u) := by
    simpa only [traitRelativeFrobenius] using relativeFrobenius_naturalityP
      (S := S₀) (φ := σ) (A := B₀) (B := B₀) (FiniteField.ringChar_prime k)
      (Scheme.isOfCharacteristic_Spec (traitResidueChar (v := v)))
      (FiniteField.frobeniusExponent k * m) (traitFrobenius_eq_iterate m) p u
  have hn : u ≫ f = f ≫ u'.asHom := hn₀
  have he : u'.asHom ≫ (e).iso.hom = (e).iso.hom ≫ u := (e).intertwines r
  have hl : u ≫ (f ≫ (e).iso.hom) = (f ≫ (e).iso.hom) ≫ u := by
    rw [← Category.assoc u f, hn, Category.assoc, he, Category.assoc]
  let Q := primeToPRationalization p S₀
  have hf : t.traitFrobeniusIso.hom = Q.map (f ≫ (e).iso.hom) := by
    rw [Functor.map_comp]
    dsimp only [traitFrobeniusIso, Iso.trans_hom, Functor.mapIso_hom]
    rw [IsIsogeny.rationalIso_hom]
    have hmap : Q.map f = homToHom0 t.traitRelativeFrobenius :=
      homPToHom0_homToHomP p t.traitRelativeFrobenius
    rw [hmap]
  rw [t.representative.tuple.rationalAction_order]
  change CategoryTheory.End.of (Q.map u ≫ t.traitFrobeniusIso.hom) =
    CategoryTheory.End.of (t.traitFrobeniusIso.hom ≫ Q.map u)
  rw [hf, ← Functor.map_comp, ← Functor.map_comp, hl]

/-- Virtual Frobenius commutes with the full rational algebra action. -/
theorem traitFrobenius_commute (r : A) :
    Commute t.traitFrobenius (t.representative.tuple.rationalAction r) := by
  let ρ := t.representative.tuple.rationalAction.toLinearMap
  let μ := LinearMap.mul ℚ (End0 B₀)
  have hlin : (μ t.traitFrobenius).comp ρ = (μ.flip t.traitFrobenius).comp ρ := by
    refine Dat.ratBasis.ext fun i => ?_
    rw [Dat.ratBasis_apply]
    exact t.traitFrobenius_commute_order (Dat.basis i)
  exact LinearMap.congr_fun hlin r

end FixedTuple

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple.IntegralRepresentation
