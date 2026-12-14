import Langlands.Shimura.PEL.HarrisKottwitzTraitFrobeniusPolynomial
import Langlands.Shimura.Unitary.PlaceTensorRealization
import Langlands.Shimura.Unitary.DivisionCondition

/-! # The rational Frobenius field of a regular Hecke fixed tuple -/

open CategoryTheory AlgebraicGeometry NumberField
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.Cohomology.EtaleSmoothProperInertia Langlands.GaloisRepresentation
open Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.Shimura.PEL Langlands.Shimura.PEL.KottwitzPointCount
open Langlands.Shimura.PEL.HarrisKottwitz Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
open scoped TensorProduct

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Shimura.PEL.KottwitzPointCount
open CentralSimpleUnitaryData HarrisKottwitzPrimeLocalTuple IntegralRepresentation
open KottwitzUnramified Global.PrimeToFiniteAdeleCoordinates IsLocalRing

variable {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    [Module.Finite ℚ A]
    {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
    {L : Type} [Field L] [NumberField L] [IsCMField L] [Algebra.IsQuadraticExtension ℚ L]
    {j : L →+* K} {τ₀ : L →+* ℂ}
    {C : HarrisSignatureCharts D.toSecondKindInvolution n (harrisCMSection E j τ₀)}
    {p : ℕ} [Fact p.Prime] {Dat : HarrisKottwitzPrimeLocalDatum D C p}
    {P : Prerequisites.{0}}
    {h : RationalProfiniteIntegerAdeleComparison}
    {hAway : PrimeToRationalProfiniteIntegerAdeleComparison h p}
    {compatibility : RelativeFiniteWeilTransitionStatement.{0}}
    {U : TameLevel D p}
    {g : D.toSecondKindInvolution.rationalInvolution.PrimeToPoints p}
    {v : FinitePlacesAbove K (rationalPrimePlace p)}
    {RW : IntegralRepresentation Dat P hAway compatibility
      (CompactOpenLevel.heckeLevel U U (MulOpposite.op g⁻¹))}
    {m : ℕ} {y : traitGeometricBase v ⟶ RW.scheme}
    (t : FixedTuple RW
      (CompactOpenLevel.heckeLeft U U (MulOpposite.op g⁻¹))
      (CompactOpenLevel.heckeRight U U (MulOpposite.op g⁻¹))
      (traitGeometricFrobenius v m) y)

private local instance : QuasiSeparatedSpace (traitGeometricBase v).obj.left :=
  inferInstanceAs (QuasiSeparatedSpace (Spec (.of (LocalResidueClosure v.1))))

variable
    (η : t.representative.tuple.AwayFrame hAway compatibility (traitAwayPoint v))
    (hη : t.representative.level.orbit (traitAwayPoint v) =
      TameOrbit.mk _ (fun x => η.1 x))

local notation "Af" => PrimeToFiniteAdeles p
local notation "V" => Af ⊗[ℚ] A
local notation "κ" => LocalResidueClosure v.1
local notation "X₀" => t.representative.tuple
local notation "λ₀" => homPToHom0 p (X₀).abelian ((X₀).dualWitness.dual P) (X₀).polarization
local notation "δ" => t.traitFramedFrobenius η hη
local notation "Fπ" => (traitFrobeniusAlgebra t).polynomial

private local instance : IsAlgClosed κ := by
  let := placeClosedResidueAlgebra v.1
  let := placeClosedResidue_isAlgClosure v.1
  exact IsAlgClosure.isAlgClosed (ResidueField (CMIntegralTraitRing v.1))

local notation "Sπ" => traitFrobeniusAlgebra t

/-- The embedding on the completed tensors furnished by the chosen frame. -/
def traitFrobeniusCenterMap (u : PrimeToFinitePlace p) :
    PlaceTensor.CenterMap u.1 K (Sπ).carrier A :=
  (Sπ).awayMap (ψ := D.harrisHodgePELForm C) (lam := λ₀)
    (hAway := hAway) (compatibility := compatibility) (Fact.out : p.Prime).ne_zero η u

theorem traitFrobeniusCenterMap_injective (u : PrimeToFinitePlace p) :
    Function.Injective (traitFrobeniusCenterMap t η u).hom :=
  (Sπ).awayMap_injective (ψ := D.harrisHodgePELForm C) (lam := λ₀)
    (hAway := hAway) (compatibility := compatibility) (Fact.out : p.Prime).ne_zero η u
    (placePrime_ne_zero (traitGeometricBase v).obj.hom (traitAwayPoint v) u)

theorem traitFrobeniusCenterMap_gen (u : PrimeToFinitePlace p) :
    (traitFrobeniusCenterMap t η u).hom (1 ⊗ₜ[ℚ] (Sπ).gen) =
      AlgebraInvolution.changeCoefficients (eval p u) ((δ).val.1 : V) := by
  have hx := t.traitFramedFrobenius_apply η hη 1
  rw [one_mul] at hx
  exact (Sπ).awayMap_gen (ψ := D.harrisHodgePELForm C) (lam := λ₀)
    (hAway := hAway) (compatibility := compatibility) (Fact.out : p.Prime).ne_zero η u
    ((δ).val.1 : V) hx


variable (cp : PlaceCharts K A (rationalPrimePlace p) n)

/-- A rational embedding realizing the Frobenius polynomial, before imposing an involution. -/
def traitFrobeniusRealization (hd : (Fπ).natDegree = n) (hs : (Fπ).Separable) :
    letI := D.finite
    letI := D.central
    letI := D.simple
    PlaceTensor.Realization K (Sπ).carrier A (Sπ).gen :=
  letI := D.finite
  letI := D.central
  letI := D.simple
  Classical.choice (PlaceTensor.realization_of_away (Sπ).adjoin hs ((Sπ).degree_eq.symm.trans hd)
    D.dimension cp (traitFrobeniusCenterMap t η) (traitFrobeniusCenterMap_injective t η))

variable (hdiv : D.IsDivision) (q₀ : ℕ) [Fact q₀.Prime] (hq : q₀ ≠ p)
    (cq : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace q₀) n)
    (wq : FinitePlacesAbove K (rationalPrimePlace q₀)) (f : D.toSecondKindInvolution.rationalInvolution.PrimeToPoints p → ℂ)
    (hs : HasRegularAwaySupportAt D q₀ hq cq wq f) (hf : f (t.traitFramedFrobenius η hη) ≠ 0)

include cp hdiv hs hf in
/-- Under regular support a nonzero test value forces the global polynomial to be irreducible. -/
theorem traitFrobeniusPolynomial_irreducible : Irreducible (Fπ) := by
  let := D.finite
  let := D.central
  let := D.simple
  obtain ⟨hd, hsep⟩ := traitFrobeniusPolynomial_of_support t η hη q₀ hq cq wq f hs hf
  exact (traitFrobeniusRealization t η cp hd hsep).irreducible hsep hdiv

/-- Field structure on the actual algebra of virtual Frobenius, obtained by transporting
absence of zero divisors from the division target. -/
@[instance_reducible] def traitFrobeniusField : Field (Sπ).carrier := by
  let := D.finite
  let := D.central
  let := D.simple
  have hreg := traitFrobeniusPolynomial_of_support t η hη q₀ hq cq wq f hs hf
  let r := traitFrobeniusRealization t η cp hreg.1 hreg.2
  let : DivisionRing A := DivisionRing.ofIsUnitOrEqZero fun a =>
    (em (a = 0)).elim Or.inr fun ha => Or.inl (hdiv a ha)
  let : IsDomain (Sπ).carrier := r.injective.isDomain r.hom
  exact fieldOfFiniteDimensional K _

end Langlands.Shimura.PEL.KottwitzPointCount
