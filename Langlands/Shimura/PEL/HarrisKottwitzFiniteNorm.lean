import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.Tactic.LinearCombination

/-! # Quadratic norms for integral changes of frame -/

namespace Langlands.Shimura.PEL.KottwitzPointCount.CrystalPeriod
open Polynomial

variable {R : Type*} [CommRing R]

/-- The norm of `x + t y` when `t` has trace one and norm `d`. -/
def quadraticNorm (d x y : R) : R := x ^ 2 + x * y + d * y ^ 2

theorem quadraticNorm_map {S : Type*} [CommRing S] (f : R →+* S) (d x y : R) :
    f (quadraticNorm d x y) = quadraticNorm (f d) (f x) (f y) := by
  simp only [quadraticNorm, map_add, map_mul, map_pow]

private theorem represented_field {k : Type*} [Field k] [Finite k] (d : k)
    (hd : IsUnit (4 * d - 1)) (u : k) : ∃ x y, quadraticNorm d x y = u := by
  let : Fintype k := Fintype.ofFinite k
  by_cases h : ringChar k = 2
  · obtain ⟨x,hx⟩ := FiniteField.isSquare_of_char_two h u
    exact ⟨x, 0, by simp [hx, quadraticNorm, sq]⟩
  · obtain ⟨a,b,hab⟩ := FiniteField.exists_root_sum_quadratic
      (f := X ^ 2 - C u) (g := C (4 * d - 1) * X ^ 2)
      (degree_X_pow_sub_C (by decide) _) (degree_C_mul_X_pow 2 hd.ne_zero)
      (FiniteField.odd_card_of_char_ne_two h)
    simp only [eval_sub, eval_pow, eval_X, eval_mul, eval_C] at hab
    refine ⟨a - b, 2 * b, ?_⟩
    unfold quadraticNorm
    linear_combination hab

/-- Multiplication by `1 + t z` squares the norm error when `z` is that error. -/
theorem quadraticNorm_correct (s d x y : R) (z : R) (hz : z = 1 - s * quadraticNorm d x y) :
    1 - s * quadraticNorm d (x - d * y * z) (y + (x + y) * z) =
      z ^ 2 * (1 - d + d * z) := by
  have h : quadraticNorm d (x - d * y * z) (y + (x + y) * z) =
      quadraticNorm d x y * (1 + z + d * z ^ 2) := by unfold quadraticNorm; ring
  rw [h, ← mul_assoc, show s * quadraticNorm d x y = 1 - z by rw [hz]; ring]
  ring

theorem quadraticNorm_lift_nilpotent (s d x y : R)
    (hz : IsNilpotent (1 - s * quadraticNorm d x y)) :
    ∃ a b, s * quadraticNorm d a b = 1 := by
  obtain ⟨n,hn⟩ := hz
  induction n generalizing x y with
  | zero =>
    rw [pow_zero] at hn
    exact ⟨x,y, by let := subsingleton_of_zero_eq_one hn.symm; exact Subsingleton.elim _ _⟩
  | succ n ih =>
    by_cases h : n = 0
    · subst n
      rw [pow_one] at hn
      exact ⟨x,y,(sub_eq_zero.mp hn).symm⟩
    let z := 1 - s * quadraticNorm d x y
    apply ih (x - d * y * z) (y + (x + y) * z)
    rw [quadraticNorm_correct s d x y z rfl, mul_pow, ← pow_mul,
      pow_eq_zero_of_le (show n+1 ≤ 2*n by omega) hn, zero_mul]

private theorem lift_residues [Finite R] (f : ∀ i : MaximalSpectrum R, R ⧸ i.asIdeal) :
    ∃ x : R, ∀ i : MaximalSpectrum R, Ideal.Quotient.mk i.asIdeal x = f i := by
  obtain ⟨z,hz⟩ := Ideal.quotientInfToPiQuotient_surj (I := MaximalSpectrum.asIdeal)
    (fun i _ => i.isCoprime_of_ne) f
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective z
  exact ⟨x, fun i => congrFun hz i⟩

/-- A symmetric unit can be normalized by a quadratic norm over any finite
commutative ring if the quadratic discriminant is a unit. -/
theorem quadraticNorm_finite [Finite R] (s d : R) (hs : IsUnit s) (hd : IsUnit (4 * d - 1)) :
    ∃ x y, s * quadraticNorm d x y = 1 := by
  classical
  have aux (i : MaximalSpectrum R) : ∃ x y : R ⧸ i.asIdeal,
      Ideal.Quotient.mk i.asIdeal s * quadraticNorm (Ideal.Quotient.mk i.asIdeal d) x y = 1 := by
    let := Ideal.Quotient.field i.asIdeal
    let f := Ideal.Quotient.mk i.asIdeal
    have : Finite (R ⧸ i.asIdeal) := Finite.of_surjective f Ideal.Quotient.mk_surjective
    have h : IsUnit (4 * f d - 1) := by simpa only [map_sub, map_mul, map_one, map_ofNat] using hd.map f
    obtain ⟨x,y,hxy⟩ := represented_field (f d) h (f (↑hs.unit⁻¹ : R))
    refine ⟨x, y, ?_⟩
    change f s * _ = _
    rw [hxy, ← map_mul, show s * (↑hs.unit⁻¹ : R) = 1 from hs.unit.mul_inv, map_one]
  choose a b hab using aux
  obtain ⟨x,hx⟩ := lift_residues a
  obtain ⟨y,hy⟩ := lift_residues b
  apply quadraticNorm_lift_nilpotent s d x y
  change _ ∈ nilradical R
  rw [IsArtinianRing.nilradical_eq_iInf, Ideal.mem_iInf]
  intro i
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [map_sub, map_one, map_mul, quadraticNorm_map, hx, hy, hab, sub_self]

end Langlands.Shimura.PEL.KottwitzPointCount.CrystalPeriod
