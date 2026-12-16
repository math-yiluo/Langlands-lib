import Langlands.Shimura.PEL.HarrisKottwitzVirtualHondaTateConjugationProof
import Langlands.Shimura.PEL.HarrisKottwitzVirtualHodgeLaw
import Langlands.Shimura.PEL.HarrisKottwitzTraitTestClass
import Langlands.Shimura.PEL.HarrisKottwitzCMEllipticity
import Langlands.RingTheory.PrimeLocalRationalScalar

/-! # The multiplier of a supported regular triple -/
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
open AlgebraInvolution hiding map_mul
open KottwitzDual KottwitzUnramified KottwitzGlobal

section Unit
variable {p : ℕ} [Fact p.Prime]
local notation "vₚ" => (PadicAlgCl.valued p).v

private theorem integral_of_value_one (x : ℚ) (h : vₚ (x : PadicAlgCl p) = 1) :
    0 ≤ (x : ℚ_[p]).valuation := by
  apply (Padic.norm_le_one_iff_val_nonneg _).mp
  rw [← PadicAlgCl.norm_extends, ← PadicAlgCl.valuation_coe]
  rw [map_ratCast, h, NNReal.coe_one]

/-- Lift a rational number of valuation one in multiplicative notation to a
unit of the localization at the residue prime. -/
def primeUnitOfValue (p : ℕ) [Fact p.Prime] (x : ℚˣ)
    (h : (PadicAlgCl.valued p).v (x.val : PadicAlgCl p) = 1) : (PrimeLocalIntegers p)ˣ :=
  unitOfRat p x (integral_of_value_one x.val h) (integral_of_value_one (p := p) _ (by
    rw [Units.val_inv_eq_inv_val, Rat.cast_inv, map_inv₀, h, inv_one]))

private theorem exists_virtualMultiplier {x : ℚˣ} {r : ℕ}
    (h : vₚ (x.val : PadicAlgCl p) = vₚ (p : PadicAlgCl p) ^ r) :
    ∃ u : (PrimeLocalIntegers p)ˣ, x = virtualMultiplier r u := by
  let q := Units.mk0 ((p : ℚ) ^ r) (pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero))
  have hq : vₚ (q.val : PadicAlgCl p) = vₚ (p : PadicAlgCl p) ^ r := by
    change vₚ (((p : ℚ) ^ r : ℚ) : PadicAlgCl p) = _
    rw [Rat.cast_pow, Rat.cast_natCast, map_pow]
  have hy : vₚ ((q⁻¹ * x).val : PadicAlgCl p) = 1 := by
    have h0 : (q.val : PadicAlgCl p) ≠ 0 := by exact_mod_cast q.ne_zero
    rw [Units.val_mul, Units.val_inv_eq_inv_val, Rat.cast_mul, Rat.cast_inv,
      map_mul, map_inv₀, h, ← hq, inv_mul_cancel₀ ((map_ne_zero (vₚ)).mpr h0)]
  refine ⟨primeUnitOfValue p _ hy, ?_⟩
  have he : Units.map (toRat p).toMonoidHom (primeUnitOfValue p _ hy) = q⁻¹ * x :=
    Units.ext (toRat_unitOfRat p _ _ _)
  change x = q * (Units.map (toRat p).toMonoidHom (primeUnitOfValue p _ hy))
  rw [he, mul_inv_cancel_left]
end Unit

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
    {p : ℕ} [Fact p.Prime] {r : ℕ}
private local instance (J : PadicField.{0} p) : CharZero J.Carrier :=
  Algebra.charZero_of_charZero (Padic p) J.Carrier

variable (C : HarrisSignatureCharts D.toSecondKindInvolution n
      (harrisCMSection E (algebraMap L K) τ₀)) (U : FrobeniusExtension.{0} p r)
    (t : KottwitzTriple D p U.field.Carrier)
local notation "J" => U.field.Carrier
local notation "R" => D.rationalInvolution
local notation "τ" => U.frobenius.restrictScalars ℚ
local notation "ν" => Points.multiplier (R) J
local notation "vₚ" => (PadicAlgCl.valued p).v

open private norm_of_elliptic embedding_mem_spectrum from
  Langlands.Shimura.PEL.HarrisKottwitzVirtualHondaTateConjugationProof

include C in
theorem elliptic_multiplier_pos (hD : D.IsDivision) (γ : D.rationalInvolution.similitudes)
    (hell : IsElliptic D γ) : 0 < (D.rationalInvolution.multiplier γ : ℚ) := by
  let := D.finite
  let := D.similitudeSubfieldField γ hD
  let := D.similitudeSubfieldBaseAlgebra γ
  let : NumberField (D.similitudeSubfield γ) := NumberField.of_module_finite K _
  have : IsSimpleRing A := D.simple
  let g : D.similitudeSubfield γ :=
    ⟨(D.rationalInvolution.underlyingUnit γ).val, Algebra.self_mem_adjoin_singleton _ _⟩
  let ι := (D.similitudeSubfield γ).val.toRingHom.toRatAlgHom
  let ρ : D.similitudeSubfield γ →+* ℂ := Classical.choice inferInstance
  have hz : g ≠ 0 := fun h => (D.rationalInvolution.underlyingUnit γ).ne_zero
    (congrArg Subtype.val h)
  have h := Complex.normSq_pos.mpr ((map_ne_zero_iff ρ ρ.injective).mpr hz)
  rw [norm_of_elliptic D C γ hell (ρ g) (embedding_mem_spectrum ι ρ g)] at h
  change 0 < ((D.rationalInvolution.multiplier γ : ℚ) : ℝ) at h
  exact_mod_cast h

omit [IsScalarTower E K A] [IsScalarTower ℚ K A] in
theorem KottwitzTriple.norm_multiplier_value (m : ℕ) :
    vₚ (U.embedding (ν (t.norm (τ) m)).val) = vₚ (U.embedding (ν t.delta).val) ^ m := by
  have he (i : ℕ) (x : J) : U.embedding (((τ) ^ i) x) =
      ((geometricFrobenius p).symm ^ i) (U.embedding x) := by
    induction i with
    | zero => rfl
    | succ i ih => rw [pow_succ', pow_succ', AlgEquiv.mul_apply, AlgEquiv.mul_apply,
        show U.embedding ((τ) _) = _ from U.arithmetic _, ih]
  induction m with
  | zero => simp [KottwitzTriple.norm]
  | succ m ih =>
    rw [KottwitzTriple.norm_succ, map_mul, Units.val_mul, map_mul, map_mul, ih, pow_succ]
    change _ * vₚ (U.embedding (((τ) ^ m) (ν t.delta).val)) = _
    rw [he, padicAlgCl_valuation_algEquiv]

omit [IsScalarTower E K A] [IsScalarTower ℚ K A] in
theorem KottwitzTriple.exists_unit_multiplier
    (hm : t.HasMatchingNorm (τ) r (U.embedding.restrictScalars ℚ))
    (hv : vₚ (U.embedding (ν t.delta).val) = vₚ (p : PadicAlgCl p)) :
    ∃ u : (PrimeLocalIntegers p)ˣ, D.rationalInvolution.multiplier t.rational = virtualMultiplier r u := by
  apply exists_virtualMultiplier
  have he := KottwitzTriple.norm_multiplier_value U t r
  rw [KottwitzTriple.matching_norm_multiplier U t hm, map_ratCast, hv] at he
  exact he

variable {C} [IsCMField K] [Module.Finite ℚ A]
    {c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n}
    {θ : ℂ →+* PadicAlgCl p} {j : ℕ}

/-- Support of the Hodge test gives all the virtual admissibility
conditions on the chosen representative of a regular elliptic class. -/
theorem supported_admissible (T : TestDatum.{0, 0, 0, 0} c θ C.hodgeFunction j)
    (i : frobeniusRegularEllipticClasses T) (hD : D.IsDivision)
    (hh : HasHodgeTranslate T (tripleRepresentative D C T i.val).delta) :
    VirtualAdmissible T.extension C T.geometric (tripleRepresentative D C T i.val) := by
  obtain ⟨hl, hc⟩ := hh.conditions (C := C)
  have hm := i.val.out.property
  obtain ⟨u, hu⟩ := KottwitzTriple.exists_unit_multiplier T.extension
    (tripleRepresentative D C T i.val) hm.2.2 hc.1
  refine ⟨T.cmUnramified, T.extension.cyclic.pos, dvd_mul_right _ _, hm, i.property,
    ⟨u, hu, ?_⟩, trivialRegularInvariant (D := D) _, hl, hc⟩
  rw [← hu]
  exact elliptic_multiplier_pos C hD _ hm.1

end Langlands.Shimura.PEL.KottwitzPointCount
