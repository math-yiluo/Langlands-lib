import Langlands.Shimura.PEL.HarrisKottwitzVirtualCMGeometric
import Langlands.Shimura.PEL.HarrisKottwitzTraitVirtualTate

/-! # A CM lift of the diagonal summand up to isogeny -/
open CategoryTheory AlgebraicGeometry IsLocalRing NumberField
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.Cohomology.EtaleSmoothProperInertia Langlands.GaloisRepresentation
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.PrimeLocalIntegers
open Langlands.Shimura.PEL.HarrisKottwitz Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.PEL.KottwitzPointCount

open CentralSimpleUnitaryData
open scoped TensorProduct
open KottwitzLocal

namespace VirtualReference

variable
    {E K A : Type}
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
    {v : FinitePlacesAbove K (rationalPrimePlace p)} {r : ℕ}
    {h : RationalProfiniteIntegerAdeleComparison}
    {hAway : PrimeToRationalProfiniteIntegerAdeleComparison h p}
    {γ : D.rationalInvolution.similitudes}
    (Z : VirtualReference C P v r hAway γ)
local notation "F" => D.similitudeSubfield γ
variable (hD : D.IsDivision)
variable (I : RationalIdempotentImage (Z.diagonalEnd hD))

open HarrisKottwitzPrimeLocalTuple.IntegralRepresentation
open private FixedTuple.traitGeometricResidueChar FixedTuple.traitGeometricSpectrumChar from
  Langlands.Shimura.PEL.HarrisKottwitzTraitVirtualGenuineFrobenius
open private FixedTuple.traitResidueCharP from Langlands.Shimura.PEL.HarrisKottwitzTraitVirtualTate

local notation "κ" => LocalResidueClosure v.1
local notation "k₀" => ResidueField (CMIntegralTraitRing v.1)
local notation "g" => (⟨(D.rationalInvolution.underlyingUnit γ : A),
  Algebra.self_mem_adjoin_singleton _ _⟩ : F)

private theorem change_residue {q : ℕ} [Fact q.Prime] {k l m : Type} [Field k] [Field l]
    [Field m] [Finite k] [CharP k q] [CharP l q] [CharP m q] [Algebra k m]
    [IsAlgClosure k m] [Algebra l m] : IsAlgClosure l m := by
  let := ZMod.algebra k q
  let := ZMod.algebra l q
  let := ZMod.algebra m q
  let : IsScalarTower (ZMod q) k m := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  let : IsScalarTower (ZMod q) l m := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  let : Algebra.IsAlgebraic (ZMod q) m := Algebra.IsAlgebraic.trans (ZMod q) k m
  exact ⟨IsAlgClosure.isAlgClosed k, Algebra.IsAlgebraic.tower_top (K := ZMod q) l⟩

private theorem cm_rank {M : Type} [Field M] [NumberField M] [IsCMField M]
    (Φ : Langlands.Global.CMType M) (alg : Algebra ℚ M) :
    Module.finrank ℚ M = 2 * CM.degree Φ := by
  have he : alg = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  subst alg
  exact Φ.two_mul_card.symm

omit [IsScalarTower ℚ K A] in
private theorem center_le (x : End0 Z.X.abelian)
    (hx : x ∈ Subalgebra.center ℚ (End0 Z.X.abelian)) : x ∈ Z.ρ.range := by
  apply (Z.commutant x).mpr
  have he (y : End0 Z.X.abelian) : comp0 _ _ _ y.asHom x.asHom =
      comp0 _ _ _ x.asHom y.asHom :=
    congrArg CategoryTheory.End.asHom (Subalgebra.mem_center_iff.mp hx y).symm
  exact ⟨he Z.X.frobenius, fun a => he (Z.X.action a)⟩

variable (θ : ℂ ≃+* PadicAlgCl p) (hell : IsElliptic D γ)

include hell in
/-- Every embedding of the CM residue field into the geometric residue field
allows a comparison with the diagonal of the supplied reference. -/
theorem nonempty_cmDiagonalIsogeny (hreg : IsRegularRational D γ) :
    letI := D.finite
    letI := D.similitudeSubfieldField γ hD
    letI := D.similitudeSubfieldBaseAlgebra γ
    letI : NumberField (F) := NumberField.of_module_finite K _
    letI := virtualFieldCM D C hD γ hell
    ∀ (T : VirtualCMModel θ r g) [Algebra (ResidueField T.trait.R) κ],
      Nonempty (Z.DiagonalIsogeny hD I (T.geometric κ) (T.geometricAction κ)) := by
  let alg : Algebra ℚ (F) := inferInstance
  let := D.finite
  let := D.similitudeSubfieldField γ hD
  let := D.similitudeSubfieldBaseAlgebra γ
  let : NumberField (F) := NumberField.of_module_finite K _
  let := virtualFieldCM D C hD γ hell
  intro T a
  let := placeClosedResidueAlgebra v.1
  let := placeClosedResidue_isAlgClosure v.1
  let : CharP k₀ p := FixedTuple.traitResidueCharP (v := v)
  let : CharP κ p := FixedTuple.traitGeometricResidueChar (v := v)
  let : IsAlgClosure (ResidueField T.trait.R) κ := change_residue (k := k₀) (q := p)
  obtain ⟨ℓ, hlt, hprime⟩ := Nat.exists_infinite_primes (p + 1)
  let : Fact ℓ.Prime := ⟨hprime⟩
  have hℓ : (ℓ : κ) ≠ 0 := by
    intro h
    have he := (Nat.prime_dvd_prime_iff_eq Fact.out hprime).mp
      ((CharP.cast_eq_zero_iff κ p ℓ).mp h)
    omega
  exact Z.nonempty_diagonalIsogeny hD I _ (T.geometricAction κ) ℓ hreg
    (T.geometric_dimension κ) (cm_rank T.Φ alg) hℓ (T.π : F)
    (T.tateRange κ Z.X.φ (FixedTuple.traitGeometricSpectrumChar (v := v)) Z.X.arithmetic
      Z.X.twist Z.ρ Z.faithful Z.center_le (Z.generator.trans Z.X.rational_frobeniusP.symm)
      Z.X.period_pos ℓ hℓ)

/-- A CM model of the virtual generator, an embedding of its residue field and
an equivariant isogeny from the geometric special fibre to the diagonal. -/
def CMLift (hell : IsElliptic D γ) : Type 1 :=
  letI := D.finite
  letI := D.similitudeSubfieldField γ hD
  letI := D.similitudeSubfieldBaseAlgebra γ
  letI : NumberField (F) := NumberField.of_module_finite K _
  letI := virtualFieldCM D C hD γ hell
  Σ T : VirtualCMModel θ r g, Σ a : Algebra (ResidueField T.trait.R) κ,
    letI := a
    Z.DiagonalIsogeny hD I (T.geometric κ) (T.geometricAction κ)

theorem nonempty_cmLift (U : FrobeniusExtension.{0} p r)
    (ha : VirtualReferenceConditions (D := D) U γ) :
    Nonempty (Z.CMLift hD I θ ha.2.1) := by
  let := D.finite
  let := D.similitudeSubfieldField γ hD
  let := D.similitudeSubfieldBaseAlgebra γ
  let : NumberField (F) := NumberField.of_module_finite K _
  let := virtualFieldCM D C hD γ ha.2.1
  obtain ⟨T⟩ := nonempty_virtualCMModel D C hD U γ θ ha
  let : CharP κ p := FixedTuple.traitGeometricResidueChar (v := v)
  let : IsAlgClosed κ := (placeClosedResidue_isAlgClosure v.1).1
  let := ZMod.algebra (ResidueField T.trait.R) p
  let := ZMod.algebra κ p
  let a := (IsAlgClosed.lift (R := ZMod p) (S := ResidueField T.trait.R) (M := κ)).toRingHom.toAlgebra
  obtain ⟨e⟩ := Z.nonempty_cmDiagonalIsogeny hD I θ ha.2.1 ha.2.2.1 T
  exact ⟨⟨T, a, e⟩⟩

end VirtualReference
end Langlands.Shimura.PEL.KottwitzPointCount
