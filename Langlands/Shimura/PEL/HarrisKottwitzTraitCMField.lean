import Langlands.Shimura.PEL.HarrisKottwitzTraitFrobeniusField
import Langlands.Shimura.PEL.HarrisKottwitzWeilGenerator

/-! # The CM field and Weil generator of a regular Hecke fixed tuple -/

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

/-- A CM extension of prescribed degree with a chosen Weil generator. -/
structure CMFrobeniusField (K : Type) [Field K] (n : ℕ) where
  carrier : Type
  [field : Field carrier]
  [numberField : NumberField carrier]
  [cm : IsCMField carrier]
  [algebra : Algebra K carrier]
  [finite : Module.Finite K carrier]
  degree : Module.finrank K carrier = n
  generator : WeilGenerator K carrier

attribute [instance] CMFrobeniusField.field CMFrobeniusField.numberField CMFrobeniusField.cm
  CMFrobeniusField.algebra CMFrobeniusField.finite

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

local notation "κ" => LocalResidueClosure v.1
local notation "X₀" => t.representative.tuple
local notation "λ₀" => homPToHom0 p (X₀).abelian ((X₀).dualWitness.dual P) (X₀).polarization
private local instance : IsAlgClosed κ := by
  let := placeClosedResidueAlgebra v.1
  let := placeClosedResidue_isAlgClosure v.1
  exact IsAlgClosure.isAlgClosed (ResidueField (CMIntegralTraitRing v.1))

local notation "Sπ" => traitFrobeniusAlgebra t
variable (cp : PlaceCharts K A (rationalPrimePlace p) n)
variable (hdiv : D.IsDivision) (q₀ : ℕ) [Fact q₀.Prime] (hq : q₀ ≠ p)
    (cq : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace q₀) n)
    (wq : FinitePlacesAbove K (rationalPrimePlace q₀)) (f : D.toSecondKindInvolution.rationalInvolution.PrimeToPoints p → ℂ)
    (hs : HasRegularAwaySupportAt D q₀ hq cq wq f) (hf : f (t.traitFramedFrobenius η hη) ≠ 0)

private def rationalActionOfField {F B : Type} [Field F] [NumberField F] [Ring B] [Algebra ℚ B]
    (i : F →+* B) : F →ₐ[ℚ] B := i.toRatAlgHom

local notation "fld" => traitFrobeniusField t η hη cp hdiv q₀ hq cq wq f hs hf
local notation "M" => (Sπ).carrier

/-- The polarization multiplier is the common squared absolute value of all conjugates. -/
def traitWeilGenerator : letI := fld; WeilGenerator K M := by
  letI := fld
  letI : NumberField M := NumberField.of_module_finite K M
  refine WeilGenerator.ofPolarized P (X₀).dualWitness λ₀ ?_
    (rationalActionOfField (Sπ).inclusion.toRingHom) (Sπ).injective
    (Sπ).gen (Sπ).adjoin t.traitFrobeniusMultiplier ?_
  · obtain ⟨_, d, μ, hd, hμ, _, he⟩ := (X₀).isPolarization
    refine ⟨d, μ, Nat.pos_of_ne_zero ?_, hμ, ?_⟩
    · intro hz
      apply (Fact.out : p.Prime).ne_one
      simpa only [hz, Nat.coprime_zero_left] using hd
    · have h := congrArg (homPToHom0 p _ _) he
      rw [homPToHom0_smul, homPToHom0_homToHomP, map_natCast] at h
      exact h.symm
  · change (X₀).dualWitness.rationalPullback P (X₀).dualWitness
      ((Sπ).inclusion (Sπ).gen).asHom λ₀ = _
    rw [(Sπ).image]
    exact t.traitFrobenius_polarization

local notation "Gπ" => traitWeilGenerator t η hη cp hdiv q₀ hq cq wq f hs hf

/-- The actual algebra of the operator as a CM field with a distinguished generator. -/
def traitCMFrobeniusField : CMFrobeniusField K n := by
  letI := fld
  letI : NumberField M := NumberField.of_module_finite K M
  letI : IsCMField K := IsCMField.ofCMExtension E K
  letI : IsCMField M := (Gπ).isCMField
  exact { carrier := M
          degree := (Sπ).degree_eq.symm.trans
            (traitFrobeniusPolynomial_of_support t η hη q₀ hq cq wq f hs hf).1
          generator := Gπ }

local notation "Tπ" => traitCMFrobeniusField t η hη cp hdiv q₀ hq cq wq f hs hf

/-- The generator acts as the original virtual Frobenius. -/
theorem traitCMFrobeniusField_image :
    (Sπ).inclusion (Tπ).generator.gen = t.traitFrobenius := (Sπ).image

/-- The CM norm of the generator is the given rational multiplier. -/
theorem traitCMFrobeniusField_norm :
    (Tπ).generator.gen * IsCMField.complexConj (Tπ).carrier (Tπ).generator.gen =
      algebraMap ℚ (Tπ).carrier (t.traitFrobeniusMultiplier : ℚ) :=
  (Tπ).generator.gen_mul_complexConj

end Langlands.Shimura.PEL.KottwitzPointCount
