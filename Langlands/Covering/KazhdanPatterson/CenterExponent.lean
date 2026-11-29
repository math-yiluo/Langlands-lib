import Langlands.Covering.KazhdanPatterson.CoverCenter
import Mathlib.Data.Int.GCD
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-! # The power exponent of the scalar center -/

namespace Langlands.KazhdanPatterson

variable {F : Type*} [Field F]

/-- The exponent describing the scalar subgroup of the center. -/
def scalarCenterExponent (n r : ℕ) (c : ℤ) : ℕ :=
  n / Int.gcd (n : ℤ) ((r : ℤ) - 1 + 2 * r * c)

/-- In a field with the full `n`-th roots of unity, requiring `a^k` to be an `n`-th
power is equivalent to requiring `a` to be an `n / gcd(n,k)`-th power. -/
theorem exists_pow_eq_zpow_iff (n : ℕ) (hn : 0 < n) {ζ : Fˣ}
    (hζ : IsPrimitiveRoot ζ n) (k : ℤ) (a : Fˣ) :
    (∃ b : Fˣ, b ^ n = a ^ k) ↔ ∃ u : Fˣ, u ^ (n / Int.gcd (n : ℤ) k) = a := by
  let g := Int.gcd (n : ℤ) k
  let m := n / g
  have hg : g ∣ n := Int.natCast_dvd_natCast.mp (Int.gcd_dvd_left (n : ℤ) k)
  have hmul : m * g = n := Nat.div_mul_cancel hg
  have hg₀ : g ≠ 0 := by
    intro h
    simp [h] at hmul
    exact hn.ne' hmul.symm
  constructor
  · rintro ⟨b, hb⟩
    let p := Int.gcdA (n : ℤ) k
    let q := Int.gcdB (n : ℤ) k
    let v := a ^ p * b ^ q
    have hbez : (g : ℤ) = (n : ℤ) * p + k * q := Int.gcd_eq_gcd_ab (n : ℤ) k
    have hv : a ^ g = v ^ n := calc
      a ^ g = a ^ ((n : ℤ) * p + k * q) := by rw [← zpow_natCast, hbez]
      _ = (a ^ p) ^ n * (a ^ k) ^ q := by rw [zpow_add, zpow_mul' a (n : ℤ), zpow_mul a k, zpow_natCast]
      _ = (a ^ p) ^ n * (b ^ q) ^ n := by
        rw [← hb, ← zpow_natCast b n, ← zpow_mul, zpow_mul' b (n : ℤ), zpow_natCast]
      _ = v ^ n := (mul_pow _ _ _).symm
    let η := a / v ^ m
    have hη : η ^ g = 1 := by
      change (a / v ^ m) ^ g = 1
      rw [div_pow, ← pow_mul, hmul, hv, div_self']
    have hprim : IsPrimitiveRoot (ζ ^ m) g := IsPrimitiveRoot.pow hn hζ hmul.symm
    have : NeZero g := ⟨hg₀⟩
    obtain ⟨j, -, hj⟩ := hprim.eq_pow_of_mem_rootsOfUnity hη
    refine ⟨ζ ^ j * v, ?_⟩
    change (ζ ^ j * v) ^ m = a
    rw [mul_pow, ← pow_mul, Nat.mul_comm j m, pow_mul, hj]
    exact div_mul_cancel _ _
  · rintro ⟨v, hv⟩
    obtain ⟨q, hq⟩ : (g : ℤ) ∣ k := Int.gcd_dvd_right (n : ℤ) k
    have hn' : (m : ℤ) * (g : ℤ) = n := by exact_mod_cast hmul
    refine ⟨v ^ q, ?_⟩
    change v ^ m = a at hv
    rw [← hv, hq, ← zpow_natCast v m, ← zpow_mul, ← zpow_natCast (v ^ q) n, ← zpow_mul]
    congr 1
    rw [← hn']
    ring

open GeneralLinear (scalar)
open GeneralLinear.Iwasawa (diagonalUnits)

attribute [local instance] trivialCoefficientAction

variable {r : ℕ} {A : Type*} [CommGroup A]

/-- The form of the center in which the exponent is placed directly on scalar parameters. -/
theorem cover_mem_center_iff_scalarCenterExponent
    (σ : CentralTwoCocycle (GeneralLinear r F) A) (H : Fˣ →* Fˣ →* A) (c : ℤ)
    (hσ : ∀ t u : Fin r → Fˣ, σ (diagonalUnits t, diagonalUnits u) = torusPairing H c t u)
    (hr : 0 < r) (hskew : ∀ a b, H b a = (H a b)⁻¹) (n : ℕ)
    (hn : 0 < n) (hnF : (n : F) ≠ 0) (hA : ∀ a : A, a ^ n = 1)
    (hrad : ∀ a, (∀ b, H a b = 1) ↔ ∃ u, u ^ n = a)
    {ζ : Fˣ} (hζ : IsPrimitiveRoot ζ n) (x : σ.Extension) :
    x ∈ Subgroup.center σ.Extension ↔
      ∃ u : Fˣ, x.right = scalar (u ^ scalarCenterExponent n r c) := by
  rw [cover_mem_center_iff_scalar_power σ H c hσ hr hskew n hnF hA hrad x]
  constructor
  · rintro ⟨a, ha, hpow⟩
    obtain ⟨u, hu⟩ := (exists_pow_eq_zpow_iff n hn hζ _ a).mp hpow
    exact ⟨u, ha.trans (congrArg scalar hu.symm)⟩
  · rintro ⟨u, hu⟩
    refine ⟨u ^ scalarCenterExponent n r c, hu,
      (exists_pow_eq_zpow_iff n hn hζ _ _).mpr ?_⟩
    exact ⟨u, rfl⟩

end Langlands.KazhdanPatterson
