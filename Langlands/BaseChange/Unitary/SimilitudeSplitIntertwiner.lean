import Langlands.Algebra.CentralSimple.UnitaryRegularSplit
import Langlands.Algebra.CentralSimple.UnitaryLocalQuadratic
import Langlands.Shimura.Unitary.CMData

/-! # Unitary intertwiners from exchanged central idempotents -/

noncomputable section

open scoped TensorProduct
open NumberField Langlands.Shimura Langlands.Shimura.AlgebraInvolution
open Langlands.CentralSimple.UnitaryLocalQuadratic Langlands.CentralSimple.UnitaryPoints

namespace Langlands.BaseChange.Unitary

set_option autoImplicit false

variable {R A : Type} [CommRing R] [Ring A] [Algebra R A] {σ : AlgebraInvolution R A}

/-- A central idempotent and its complementary image under the involution. -/
structure SimilitudeExchange (σ : AlgebraInvolution R A) where
  e : A
  idem : e * e = e
  central (x : A) : e * x = x * e
  exchange : σ e = 1 - e

namespace SimilitudeExchange

variable (P : SimilitudeExchange σ)

/-- Use the first argument on the selected summand and the second on its complement. -/
def join (x y : A) : A := P.e * x + (1 - P.e) * y

theorem join_self (x : A) : P.join x x = x := by
  rw [join, ← add_mul, add_sub_cancel, one_mul]

theorem join_mul (x y z w : A) : P.join x y * P.join z w = P.join (x * z) (y * w) := by
  have hl (a b : A) : P.e * P.join a b = P.e * a := by
    rw [join, mul_add, ← mul_assoc, P.idem, ← mul_assoc, mul_sub, mul_one, P.idem,
      sub_self, zero_mul, add_zero]
  have hr (a b : A) : (1 - P.e) * P.join a b = (1 - P.e) * b := by
    rw [sub_mul, one_mul, hl, join, add_sub_cancel_left]
  have hc : P.join x y * (1 - P.e) = (1 - P.e) * P.join x y := by
    rw [mul_sub, sub_mul, mul_one, one_mul, P.central]
  change P.join x y * (P.e * z + (1 - P.e) * w) = _
  rw [mul_add, ← mul_assoc, ← P.central, hl, ← mul_assoc (P.join x y), hc, hr,
    mul_assoc, mul_assoc (1 - P.e)]
  rfl

theorem involution_join (x y : A) : σ (P.join x y) = P.join (σ y) (σ x) := by
  have hc : σ x * (1 - P.e) = (1 - P.e) * σ x := by
    rw [mul_sub, sub_mul, mul_one, one_mul, P.central]
  rw [join, σ.apply_add, σ.apply_mul, σ.apply_mul, σ.linear.map_sub, σ.apply_one,
    P.exchange, sub_sub_cancel, hc, ← P.central, add_comm, join]

/-- On one summand use the given unit, on the other its inverse adjoint. -/
def correction (u : Aˣ) : σ.similitudes := by
  let v : Aˣ := σ.inverseUnits u
  let w : Aˣ :=
    { val := P.join u v
      inv := P.join (↑u⁻¹) (↑v⁻¹)
      val_inv := by rw [P.join_mul, Units.mul_inv, Units.mul_inv, P.join_self]
      inv_val := by rw [P.join_mul, Units.inv_mul, Units.inv_mul, P.join_self] }
  refine ⟨(w, 1), (σ.mem_similitudes_iff _).mpr ?_⟩
  change P.join u (σ (↑u⁻¹)) * σ (P.join u (σ (↑u⁻¹))) = algebraMap R A 1
  rw [P.involution_join, σ.apply_apply, P.join_mul, Units.mul_inv, ← σ.apply_mul,
    Units.mul_inv, σ.apply_one, P.join_self, _root_.map_one]

private theorem inverse_intertwines (u : Aˣ) (x y : σ.similitudes)
    (hm : σ.multiplier x = σ.multiplier y)
    (hu : u * σ.underlyingUnit x = σ.underlyingUnit y * u) :
    σ.inverseUnits u * σ.underlyingUnit x = σ.underlyingUnit y * σ.inverseUnits u := by
  have he (z : σ.similitudes) : σ.underlyingUnit z =
      scalarUnits (σ.multiplier z) * σ.inverseUnits (σ.underlyingUnit z) := z.property
  have h := congrArg σ.inverseUnits hu
  rw [_root_.map_mul, _root_.map_mul] at h
  rw [he x, he y, hm, ← mul_assoc, ← (scalarUnits_commute _ _).eq, mul_assoc, h, ← mul_assoc]

/-- The same correction works for every pair intertwined by the given unit
with equal multipliers. -/
theorem correction_intertwines (u : Aˣ) (x y : σ.similitudes)
    (hm : σ.multiplier x = σ.multiplier y)
    (hu : u * σ.underlyingUnit x = σ.underlyingUnit y * u) :
    P.correction u * x = y * P.correction u := by
  apply Subtype.ext
  apply Prod.ext
  · apply Units.ext
    let v := σ.inverseUnits u
    change P.join u v * (σ.underlyingUnit x : A) = (σ.underlyingUnit y : A) * P.join u v
    rw [← P.join_self (σ.underlyingUnit x), ← P.join_self (σ.underlyingUnit y),
      P.join_mul, P.join_mul]
    exact congrArg₂ P.join (congrArg Units.val hu)
      (congrArg Units.val (inverse_intertwines u x y hm hu))
  · change 1 * σ.multiplier x = σ.multiplier y * 1
    rwa [one_mul, mul_one]

end SimilitudeExchange

section Geometric

variable {k M B Ω T : Type} [Field k] [NumberField k] [IsTotallyReal k]
  [Field M] [NumberField M] [IsTotallyComplex M] [Algebra k M] [Algebra.IsQuadraticExtension k M]
  [Ring B] [Algebra k B] [Algebra M B] [IsScalarTower k M B]
  [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] [CommRing T] [Algebra k T]

/-- Splitting the quadratic center over a geometric field also gives an exchange
idempotent after any further coefficient map, including the Weil test algebra. -/
def geometricSimilitudeExchange (s : SecondKindInvolution k M B) (f : Ω →ₐ[k] T) :
    SimilitudeExchange (s.involution.baseChange T) := by
  let r := (IsAlgClosed.exists_pow_nat_eq (algebraMap k Ω (skewSq k M)) zero_lt_two).choose
  have hr : r ^ 2 = algebraMap k Ω (skewSq k M) :=
    (IsAlgClosed.exists_pow_nat_eq (algebraMap k Ω (skewSq k M)) zero_lt_two).choose_spec
  let z := changeCoefficients (A := M) f (splitIdempotent k M r)
  let j := centerMap k M B T
  refine ⟨j z, ?_, centerMap_commute k M B T z, ?_⟩
  · rw [← _root_.map_mul]
    exact congrArg j (by unfold z; rw [← _root_.map_mul, (splitIdempotent_idem k M hr).eq])
  · have hc (w : T ⊗[k] M) : s.involution.baseChange T (j w) = j ((conj k M).baseChange T w) := by
      induction w using TensorProduct.inductionOn with
      | tmul t m =>
        change t ⊗ₜ[k] s.involution (algebraMap M B m) = t ⊗ₜ[k] algebraMap M B (conj k M m)
        rw [s.onCenter, Langlands.GroupScheme.SU3Root.conjugation_unique k M _
          (cmConjugation_ne_one k M)]
        rfl
      | add a b ha hb => rw [map_add, apply_add, ha, hb, apply_add, map_add]
    have he : (conj k M).baseChange Ω (splitIdempotent k M r) = 1 - splitIdempotent k M r :=
      localConj_splitIdempotent k M hr
    rw [hc, show (conj k M).baseChange T z = 1 - z by
      unfold z
      rw [← changeCoefficients_involution, he, map_sub, _root_.map_one], map_sub, _root_.map_one]

end Geometric

end Langlands.BaseChange.Unitary
