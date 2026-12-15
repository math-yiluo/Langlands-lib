import Langlands.Shimura.PEL.HarrisKottwitzVirtualWittValuation
import Langlands.Shimura.PEL.HarrisKottwitzVirtualFrameScalar
import Mathlib.RingTheory.Ideal.GoingUp

/-! # Comparing geometric coefficients with rational Witt vectors -/
noncomputable section
open Langlands.DieudonneModule IsLocalRing
open scoped WithZero NumberField

set_option quotPrecheck false
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.PEL.KottwitzPointCount
open KottwitzLocal KottwitzUnramified

private theorem extend_residue {R S k : Type} [CommRing R] [CommRing S] [Field k]
    [IsAlgClosed k] [Algebra R S] [Algebra.IsIntegral R S] [FaithfulSMul R S]
    (f : R →+* k) (hf : Function.Surjective f) :
    ∃ g : S →+* k, ∀ x, g (algebraMap R S x) = f x := by
  have := RingHom.ker_isMaximal_of_surjective f hf
  obtain ⟨Q, hQ, hQP⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := S) (RingHom.ker f)
  let := Ideal.Quotient.field (RingHom.ker f)
  let := Ideal.Quotient.field Q
  let : Algebra (R ⧸ RingHom.ker f) k := (RingHom.quotientKerEquivOfSurjective hf).toRingHom.toAlgebra
  let φ : (S ⧸ Q) →ₐ[R ⧸ RingHom.ker f] k := IsAlgClosed.lift
  exact ⟨φ.toRingHom.comp (Ideal.Quotient.mk Q), fun x =>
    φ.commutes (Ideal.Quotient.mk (RingHom.ker f) x)⟩

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [PerfectRing k p]
local notation "W" => WittVector p k
local notation "F" => FractionRing W
local notation "B" => AlgebraicClosure F
local notation "ι" => algebraMap W F
local notation "ι'" => algebraMap F B
local notation "ν" => (PadicAlgCl.valued p).v

/-- An embedding into an algebraic closure of the Witt fractions, compatible
with the canonical embedding of the base and a chosen extension of reduction. -/
structure WittClosure where
  map : PadicAlgCl p →+* B
  base : ∀ a : ℚ_[p], map (algebraMap ℚ_[p] (PadicAlgCl p) a) = ι' (padicToWittFraction p k a)
  reduce : integralClosure W B →+* k
  reduce_base : ∀ a : W, reduce (algebraMap W (integralClosure W B) a) = WittVector.constantCoeff a

namespace WittClosure
variable {p k}

omit [PerfectRing k p] in
theorem exists_extension [IsAlgClosed k] {J : Type} [Field J] [Algebra ℚ_[p] J]
    (j : J →ₐ[ℚ_[p]] PadicAlgCl p) (i : J →+* F)
    (hi : ∀ a : ℚ_[p], i (algebraMap ℚ_[p] J a) = padicToWittFraction p k a) :
    ∃ C : WittClosure p k, ∀ x, C.map (j x) = ι' (i x) := by
  let : Algebra J (PadicAlgCl p) := j.toRingHom.toAlgebra
  have : IsScalarTower ℚ_[p] J (PadicAlgCl p) := IsScalarTower.of_algebraMap_eq fun a =>
    (j.commutes a).symm
  have : Algebra.IsAlgebraic J (PadicAlgCl p) := Algebra.IsAlgebraic.tower_top (K := ℚ_[p]) J
  let : Algebra J B := ((ι').comp i).toAlgebra
  let g : PadicAlgCl p →ₐ[J] B := IsAlgClosed.lift
  have hg (x : J) : g (j x) = ι' (i x) := g.commutes x
  have hb (a : ℚ_[p]) : g (algebraMap ℚ_[p] (PadicAlgCl p) a) = ι' (padicToWittFraction p k a) := by
    rw [← j.commutes, hg, hi]
  have : FaithfulSMul W (integralClosure W B) := by
    apply (faithfulSMul_iff_algebraMap_injective W _).mpr
    intro a b h
    exact IsFractionRing.injective W F ((ι').injective (congrArg Subtype.val h))
  obtain ⟨r, hr⟩ := extend_residue (S := integralClosure W B) WittVector.constantCoeff
    (WittVector.constantCoeff_surjective p (R := k))
  exact ⟨⟨g.toRingHom, hb, r, hr⟩, hg⟩

variable (C : WittClosure p k)

omit [PerfectRing k p] in
theorem integral {x : PadicAlgCl p} (hx : ν x ≤ 1) : IsIntegral W (C.map x) := by
  have hI : IsIntegral (LocalGalois.baseIntegers ℚ_[p]) x :=
    (LocalGalois.integral_iff_mem_spectralIntegers ℚ_[p] (PadicAlgCl p) x).mpr
      (by rw [PadicAlgCl.valuation_def] at hx; exact NNReal.coe_le_one.mpr hx)
  let φ : LocalGalois.baseIntegers ℚ_[p] →+* ℤ_[p] :=
    { toFun := fun a => ⟨(a : ℚ_[p]), by
        have ha := a.2
        rw [Valuation.mem_valuationSubring_iff] at ha
        exact_mod_cast ha⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  apply IsIntegral.map_of_comp_eq ((padicToWitt p k).comp φ) C.map _ hI
  symm
  apply RingHom.ext
  intro a
  exact (C.base (algebraMap ℤ_[p] ℚ_[p] (φ a))).trans
    (congrArg (ι') (padicToWittFraction_algebraMap p k _))

/-- Reduction to the given residue field using this embedding. -/
def reduction : geometricIntegers p →+* k := C.reduce.comp
  ((C.map.comp (geometricIntegers p).subtype).codRestrict (integralClosure W B)
    fun x => C.integral x.property)

omit [PerfectRing k p] in
theorem reduction_eq (x : geometricIntegers p) (a : W)
    (h : C.map x.val = ι' (ι a)) : C.reduction x = WittVector.constantCoeff a := by
  rw [← C.reduce_base]
  apply congrArg C.reduce
  exact Subtype.ext h

omit [PerfectRing k p] in
private theorem reduction_zero (x : geometricIntegers p) (hx : x ∈ maximalIdeal (geometricIntegers p)) :
    C.reduction x = 0 := by
  have hx' : ν x.val < 1 :=
    (Valuation.Integer.not_isUnit_iff_valuation_lt_one (v := ν) (x := x)).mp hx
  have hp : (p : PadicAlgCl p) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hp' : 0 < ν p := pos_iff_ne_zero.mpr ((ν).ne_zero_iff.mpr hp)
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hp' hx'
  let y : geometricIntegers p := ⟨x.val ^ m / p, by
    change ν _ ≤ 1
    rw [map_div₀, map_pow, div_le_one hp']
    exact hm.le⟩
  have he : x ^ m = y * (p : geometricIntegers p) := by
    ext
    change x.val ^ m = (x.val ^ m / p) * _
    rw [show (↑(p : geometricIntegers p) : PadicAlgCl p) = (p : PadicAlgCl p) from
      map_natCast (geometricIntegers p).subtype p, div_mul_cancel₀ _ hp]
  have hz := congrArg C.reduction he
  rw [map_pow, map_mul, map_natCast, CharP.cast_eq_zero k p, mul_zero] at hz
  exact eq_zero_of_pow_eq_zero hz

/-- Residue field embedding induced by the coefficient comparison. -/
def residueEmbedding : ResidueField (geometricIntegers p) →+* k :=
  Ideal.Quotient.lift _ C.reduction C.reduction_zero

omit [PerfectRing k p] in
theorem residueEmbedding_apply (x : geometricIntegers p) :
    C.residueEmbedding (residue _ x) = C.reduction x := rfl

theorem integral_of_eq {x : PadicAlgCl p} {y : F} (he : C.map x = ι' y) (hx : ν x ≤ 1) :
    ∃ a : W, ι a = y := by
  have h := C.integral hx
  rw [he] at h
  exact IsIntegrallyClosed.isIntegral_iff.mp
    ((isIntegral_algHom_iff (IsScalarTower.toAlgHom W F B) (algebraMap F B).injective).mp h)

theorem unit_of_eq {x : PadicAlgCl p} {y : F} (he : C.map x = ι' y) (hx : ν x = 1) :
    ∃ a : Wˣ, ι a.val = y := by
  obtain ⟨a, ha⟩ := C.integral_of_eq he hx.le
  obtain ⟨b, hb⟩ := C.integral_of_eq (x := x⁻¹) (y := y⁻¹)
    (by rw [map_inv₀, he, map_inv₀]) (by rw [map_inv₀, hx, inv_one])
  have hy : y ≠ 0 := by
    intro h
    rw [h, map_zero, map_eq_zero] at he
    simp [he] at hx
  have hu : IsUnit a := IsUnit.of_mul_eq_one b <| by
    apply IsFractionRing.injective W F
    rw [map_mul, ha, hb, mul_inv_cancel₀ hy, map_one]
  exact ⟨hu.unit, ha⟩

theorem order_of_eq {x : PadicAlgCl p} {y : F} (he : C.map x = ι' y) (m : ℤ)
    (hx : ν x = ν ((p : PadicAlgCl p) ^ m)) : y ≠ 0 ∧ wittOrder p k y = m := by
  have hp : (p : PadicAlgCl p) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hp' : (p : F) ≠ 0 := by
    rw [← map_natCast ι]
    exact (map_ne_zero_iff _ (IsFractionRing.injective W F)).mpr (WittVector.p_nonzero p k)
  obtain ⟨a, ha⟩ := C.unit_of_eq (x := x / p ^ m) (y := y / p ^ m)
    (by rw [map_div₀, he, map_div₀, map_zpow₀, map_zpow₀, map_natCast, map_natCast])
    (by rw [map_div₀, hx, div_self ((ν).ne_zero_iff.mpr (zpow_ne_zero _ hp))])
  have ha₀ := (a.isUnit.map (ι)).ne_zero
  rw [← (eq_div_iff (zpow_ne_zero _ hp')).mp ha]
  refine ⟨mul_ne_zero ha₀ (zpow_ne_zero _ hp'), ?_⟩
  rw [wittOrder_mul p k ha₀ (zpow_ne_zero _ hp'), wittOrder_p_zpow]
  simp [wittOrder, wittValuation_unit]

end WittClosure
end Langlands.Shimura.PEL.KottwitzPointCount
