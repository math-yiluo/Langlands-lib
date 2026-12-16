import Langlands.Covering.KazhdanPatterson.KPGeneralPowerDescent
import Langlands.BaseChange.AuxiliaryInducingGroup
import Mathlib.RingTheory.Artinian.Algebra

/-! # Roots of unity in a primary matrix algebra -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Langlands.KazhdanPatterson

open _root_.Polynomial _root_.Algebra
open GeneralLinear (scalar)
open scoped Classical

variable {F : Type*} [Field F] {r n : ℕ}
local notation "M" => Matrix (Fin r) (Fin r) F

/-- Every polynomial in a primary matrix is either invertible or nilpotent. -/
def KPPrimary (x : GeneralLinear r F) : Prop :=
  ∀ a ∈ F[x.val], IsUnit a ∨ IsNilpotent a

namespace KPPrimary
variable {x y : GeneralLinear r F}

/-- This includes arbitrary Jordan blocks with a common irreducible factor. -/
theorem of_dvd_pow {p : F[X]} (hp : Irreducible p) {k : ℕ}
    (hx : x.val.charpoly ∣ p ^ k) : KPPrimary x := by
  have he : aeval x.val (p ^ k) = 0 := by
    obtain ⟨q, hq⟩ := hx
    rw [hq, map_mul, Matrix.aeval_self_charpoly, zero_mul]
  intro a ha
  rw [adjoin_singleton_eq_range_aeval] at ha
  obtain ⟨q, rfl⟩ := ha
  change IsUnit (aeval x.val q) ∨ IsNilpotent (aeval x.val q)
  by_cases h : p ∣ q
  · right
    obtain ⟨t, ht⟩ := h
    refine ⟨k, ?_⟩
    rw [← map_pow, ht, mul_pow, map_mul, he, zero_mul]
  · left
    have hc : IsCoprime (p ^ k) q := (hp.coprime_iff_not_dvd.mpr h).pow_left
    obtain ⟨s, t, hst⟩ := hc
    apply IsUnit.of_mul_eq_one_right (aeval x.val t)
    simpa only [map_add, map_mul, he, mul_zero, zero_add, map_one] using
      congrArg (aeval x.val) hst

theorem of_mem (hx : KPPrimary x) (hy : y.val ∈ F[x.val]) : KPPrimary y :=
  fun a ha => hx a (adjoin_singleton_le hy ha)

theorem pow (hx : KPPrimary x) (k : ℕ) : KPPrimary (x ^ k) := by
  apply hx.of_mem
  rw [Units.val_pow_eq_pow_val]
  exact pow_mem (self_mem_adjoin_singleton F x.val) k

theorem scalar_mul (hx : KPPrimary x) (a : Fˣ) : KPPrimary (scalar a * x) := by
  apply hx.of_mem
  exact mul_mem ((F[x.val]).algebraMap_mem a.val) (self_mem_adjoin_singleton F x.val)

theorem conj (hx : KPPrimary x) (u : GeneralLinear r F) : KPPrimary (u * x * u⁻¹) := by
  let f : M →ₐ[F] M :=
    { toFun := fun z => u.val * z * u.inv
      map_one' := by simp
      map_mul' := fun a b => by simp [mul_assoc]
      map_zero' := by simp
      map_add' := fun a b => by simp [mul_add, add_mul]
      commutes' := fun a => by rw [← Algebra.commutes, mul_assoc, Units.val_inv, mul_one] }
  intro a ha
  change a ∈ F[f x.val] at ha
  rw [← AlgHom.map_adjoin_singleton] at ha
  obtain ⟨z, hz, rfl⟩ := ha
  exact (hx z hz).imp (fun h => h.map f) (fun h => h.map f)

variable [CharZero F] [NeZero n]

private theorem scalar_torsion {A : Type*} [CommRing A] [Nontrivial A] [Algebra F A]
    (hζ : (primitiveRoots n F).Nonempty) (hl : ∀ a : A, IsUnit a ∨ IsNilpotent a)
    {z : A} (hz : z ^ n = 1) : ∃ a : rootsOfUnity n F, algebraMap F A a.val.val = z := by
  obtain ⟨m, hm⟩ := Ideal.exists_maximal A
  let L := A ⧸ m
  let : Field L := Ideal.Quotient.field m
  let i := Ideal.Quotient.mkₐ F m
  obtain ⟨ζ, hζ⟩ := hζ
  have hu := isPrimitiveRoot_of_mem_primitiveRoots hζ
  have hi : (i z) ^ n = 1 := by rw [← map_pow, hz, map_one]
  obtain ⟨j, _, hj⟩ := (hu.map_of_injective (algebraMap F L).injective).eq_pow_of_pow_eq_one hi
  rw [← map_pow] at hj
  let a := (hu.isUnit (NeZero.ne n)).unit ^ j
  have ha : a.val = ζ ^ j := by simp [a]
  have han : a.val ^ n = 1 := by rw [ha, pow_right_comm, hu.pow_eq_one, one_pow]
  let b := algebraMap F A a.val
  have hb : b ^ n = 1 := by rw [← map_pow, han, map_one]
  have hn : IsNilpotent (z - b) := by
    refine (hl _).resolve_left ?_
    intro h
    have he : i (z - b) = 0 := by
      unfold b
      rw [map_sub, i.commutes, ha, hj, sub_self]
    exact (h.map i).ne_zero he
  let P : A[X] := X ^ n - 1
  have hp : aeval z P = 0 := by simp [P, hz]
  have hd : IsUnit (aeval z (derivative P)) := by
    have hN : IsUnit (n : A) := by
      simpa using (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (NeZero.ne n) : (n : F) ≠ 0)).map
        (algebraMap F A)
    have hzu : IsUnit z := (isUnit_pow_iff (NeZero.ne n)).mp (hz.symm ▸ isUnit_one)
    simpa [P, derivative_X_pow] using hN.mul (hzu.pow (n - 1))
  refine ⟨⟨a, (mem_rootsOfUnity' ..).mpr han⟩, ?_⟩
  exact (existsUnique_nilpotent_sub_and_aeval_eq_zero
    (show IsNilpotent (aeval z P) by simp [hp]) hd).unique
      (y₁ := b) ⟨hn, by simp [P, hb]⟩ ⟨by simp, hp⟩

/-- Torsion in the algebra of a primary matrix is scalar for split order. -/
theorem exists_scalar (hr : 0 < r) (hζ : (primitiveRoots n F).Nonempty) (hx : KPPrimary x)
    (hy : y.val ∈ F[x.val]) (he : y ^ n = 1) : ∃ a : rootsOfUnity n F, scalar a.val = y := by
  let : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  let S := F[x.val]
  let z : S := ⟨y.val, hy⟩
  let : IsArtinianRing S := .of_finite F S
  have hz : z ^ n = 1 := by
    apply Subtype.ext
    change y.val ^ n = 1
    rw [← Units.val_pow_eq_pow_val, he, Units.val_one]
  have hl (a : S) : IsUnit a ∨ IsNilpotent a := by
    rcases hx _ a.property with hu | ⟨k, hk⟩
    · left
      exact IsArtinianRing.isUnit_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_injective
        (show Function.Injective S.subtype from Subtype.val_injective) hu.mem_nonZeroDivisors)
    · exact Or.inr ⟨k, Subtype.ext hk⟩
  obtain ⟨a, ha⟩ := scalar_torsion hζ hl hz
  exact ⟨a, Units.ext (congrArg Subtype.val ha)⟩

/-- A primary root differs from any polynomial root by a scalar root of unity. -/
theorem scalar_mul_of_polynomial (hr : 0 < r) (hζ : (primitiveRoots n F).Nonempty)
    (hx : KPPrimary x) (hy : y.val ∈ F[(x ^ n).val]) (he : y ^ n = x ^ n) :
    ∃ a : rootsOfUnity n F, scalar a.val * y = x := by
  have hm : y.val ∈ F[x.val] := by
    apply adjoin_singleton_le (S := F[x.val]) _ hy
    rw [Units.val_pow_eq_pow_val]
    exact pow_mem (self_mem_adjoin_singleton F x.val) n
  have hi : (y⁻¹).val ∈ F[x.val] := by
    apply adjoin_singleton_le hm
    have h := BaseChange.ResidueRigidity.inv_mem_adjoin_of_isUnit y.isUnit
    rwa [show y.isUnit.unit = y from Units.ext rfl] at h
  have hc : Commute x y := Units.ext (commute_of_mem_adjoin_singleton_of_commute hm
    (Commute.refl x.val)).eq
  have ht : (x / y) ^ n = 1 := by rw [hc.div_pow, he, div_self']
  obtain ⟨a, ha⟩ := hx.exists_scalar hr hζ (y := x / y)
    (by rw [div_eq_mul_inv]; exact mul_mem (self_mem_adjoin_singleton F x.val) hi) ht
  exact ⟨a, by rw [ha, div_mul_cancel]⟩

end KPPrimary
end Langlands.KazhdanPatterson
