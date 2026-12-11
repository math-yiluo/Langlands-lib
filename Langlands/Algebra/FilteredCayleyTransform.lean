import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Group.Invertible.Basic
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Group.Submonoid.BigOperators
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum

/-!
# The Cayley transform on a nilpotent filtration

Let `R` be a ring in which `2` is invertible, and let `F 0 ⊇ F 1 ⊇ ⋯` be additive subgroups
with `F a * F b ⊆ F (a + b)` and `F m = 0`. Elements of `F 1` are nilpotent, so `1 - x` is
invertible for `x ∈ F 1`, with inverse the truncated geometric series. The Cayley transform
`x ↦ (1 + x)(1 - x)⁻¹` is then a bijection from `F 1` onto `1 + F 1`, with inverse
`u ↦ (u - 1)(u + 1)⁻¹`. Both maps are polynomial. The inverse transform is linear to first
order along the filtration, which makes left multiplication triangular in Cayley coordinates.
It commutes with ring endomorphisms, and an anti-involution preserving `F 1` corresponds to
negation exactly on the unitary elements.
-/

open Finset

namespace Langlands.Algebra

variable {R : Type*} [Ring R]

/-- A decreasing sequence of additive subgroups of `R` with `F a * F b ⊆ F (a + b)` that
vanishes from index `m` on. -/
structure IsNilpotentFiltration (F : ℕ → AddSubgroup R) (m : ℕ) : Prop where
  antitone : Antitone F
  mul_mem : ∀ {a b : ℕ} {x y : R}, x ∈ F a → y ∈ F b → x * y ∈ F (a + b)
  eq_bot : F m = ⊥

/-- The truncated geometric series `∑_{i ≤ m} x ^ i`. -/
def truncGeomSum (m : ℕ) (x : R) : R := ∑ i ∈ range (m + 1), x ^ i

/-- The Cayley transform `x ↦ (1 + x)(1 - x)⁻¹ = 2 (1 - x)⁻¹ - 1`, with the inverse written as
a truncated geometric series. -/
def nilCayley (m : ℕ) (x : R) : R := 2 * truncGeomSum m x - 1

/-- The inverse Cayley transform `u ↦ (u - 1)(u + 1)⁻¹ = 1 - 2 (1 + u)⁻¹`, with
`2 (1 + u)⁻¹ = (1 - (1 - u) / 2)⁻¹` written as a truncated geometric series. -/
def nilCayleyInv [Invertible (2 : R)] (m : ℕ) (u : R) : R := 1 - truncGeomSum m ((1 - u) * ⅟2)

namespace IsNilpotentFiltration

variable {F : ℕ → AddSubgroup R} {m : ℕ} (hF : IsNilpotentFiltration F m)
include hF

theorem mem_of_le {a b : ℕ} (hab : a ≤ b) {x : R} (hx : x ∈ F b) : x ∈ F a :=
  hF.antitone hab hx

theorem pow_succ_mem {x : R} (hx : x ∈ F 1) (k : ℕ) : x ^ (k + 1) ∈ F (k + 1) := by
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    rw [pow_succ]
    exact hF.mul_mem ih hx

theorem pow_eq_zero {x : R} (hx : x ∈ F 1) : x ^ (m + 1) = 0 := by
  have h := hF.mem_of_le (Nat.le_succ m) (hF.pow_succ_mem hx m)
  rw [hF.eq_bot] at h
  exact h

theorem sub_mul_geomSum {x : R} (hx : x ∈ F 1) : (1 - x) * truncGeomSum m x = 1 := by
  rw [truncGeomSum, mul_neg_geom_sum, hF.pow_eq_zero hx, sub_zero]

theorem geomSum_mul_sub {x : R} (hx : x ∈ F 1) : truncGeomSum m x * (1 - x) = 1 := by
  rw [truncGeomSum, geom_sum_mul_neg, hF.pow_eq_zero hx, sub_zero]

theorem geomSum_sub_one_mem {x : R} (hx : x ∈ F 1) : truncGeomSum m x - 1 ∈ F 1 := by
  rw [truncGeomSum, sum_range_succ', pow_zero, add_sub_cancel_right]
  exact sum_mem fun i _ => hF.mem_of_le (Nat.le_add_left 1 i) (hF.pow_succ_mem hx i)

/-- The truncated geometric series of `x ∈ F 1` is the inverse of `1 - x`. -/
theorem geomSum_eq_of_mul {x y : R} (hx : x ∈ F 1) (h : (1 - x) * y = 1) :
    truncGeomSum m x = y := by
  calc truncGeomSum m x = truncGeomSum m x * ((1 - x) * y) := by rw [h, mul_one]
    _ = y := by rw [← mul_assoc, hF.geomSum_mul_sub hx, one_mul]

omit hF in
theorem two_mul_mem {k : ℕ} {x : R} (hx : x ∈ F k) : 2 * x ∈ F k := by
  rw [two_mul]
  exact add_mem hx hx

theorem mul_mul_sub_mem {k : ℕ} {g y g' : R} (hg : g - 1 ∈ F 1) (hg' : g' - 1 ∈ F 1)
    (hy : y ∈ F k) : g * y * g' - y ∈ F (k + 1) := by
  have h1 : (g - 1) * y ∈ F (k + 1) := by
    rw [add_comm]
    exact hF.mul_mem hg hy
  have h2 : y * (g' - 1) ∈ F (k + 1) := hF.mul_mem hy hg'
  have h3 : (g - 1) * y * (g' - 1) ∈ F (k + 1) :=
    hF.mem_of_le (Nat.le_succ _) (hF.mul_mem h1 hg')
  have he : g * y * g' - y = (g - 1) * y + y * (g' - 1) + (g - 1) * y * (g' - 1) := by
    noncomm_ring
  rw [he]
  exact add_mem (add_mem h1 h2) h3

theorem mul_mul_mem {k : ℕ} {g y g' : R} (hg : g - 1 ∈ F 1) (hg' : g' - 1 ∈ F 1)
    (hy : y ∈ F k) : g * y * g' ∈ F k := by
  have h := add_mem (hF.mem_of_le (Nat.le_succ k) (hF.mul_mul_sub_mem hg hg' hy)) hy
  rwa [sub_add_cancel] at h

omit hF in
theorem one_sub_mem {x : R} (hx : x - 1 ∈ F 1) : 1 - x ∈ F 1 := by
  rw [← neg_sub]
  exact neg_mem hx

/-- The difference of two inverses `(1 - p)⁻¹ - (1 - q)⁻¹ = (1 - p)⁻¹ (p - q) (1 - q)⁻¹`. -/
theorem geomSum_sub_geomSum {p q : R} (hp : p ∈ F 1) (hq : q ∈ F 1) :
    truncGeomSum m p - truncGeomSum m q = truncGeomSum m p * (p - q) * truncGeomSum m q := by
  have he : p - q = (1 - q) - (1 - p) := by abel
  rw [he, mul_sub, sub_mul, mul_assoc, hF.sub_mul_geomSum hq, mul_one, hF.geomSum_mul_sub hp,
    one_mul]

theorem cayley_sub_one_mem {x : R} (hx : x ∈ F 1) : nilCayley m x - 1 ∈ F 1 := by
  have he : nilCayley m x - 1 = 2 * (truncGeomSum m x - 1) := by
    rw [nilCayley]
    noncomm_ring
  rw [he]
  exact IsNilpotentFiltration.two_mul_mem (hF.geomSum_sub_one_mem hx)

theorem cayley_sub_cayley_mem {k : ℕ} {x y : R} (hx : x ∈ F 1) (hy : y ∈ F 1)
    (hxy : x - y ∈ F k) : nilCayley m x - nilCayley m y ∈ F k := by
  have he : nilCayley m x - nilCayley m y = 2 * (truncGeomSum m x - truncGeomSum m y) := by
    rw [nilCayley, nilCayley]
    noncomm_ring
  rw [he, hF.geomSum_sub_geomSum hx hy]
  exact IsNilpotentFiltration.two_mul_mem (hF.mul_mul_mem (hF.geomSum_sub_one_mem hx)
    (hF.geomSum_sub_one_mem hy) hxy)

/-- The Cayley transform of `-x` is the inverse of that of `x`. -/
theorem cayley_neg_mul_cayley {x : R} (hx : x ∈ F 1) : nilCayley m (-x) * nilCayley m x = 1 := by
  have hnx : -x ∈ F 1 := neg_mem hx
  have h1 : nilCayley m x = (1 + x) * truncGeomSum m x := by
    have h := hF.sub_mul_geomSum hx
    rw [nilCayley]
    calc 2 * truncGeomSum m x - 1 = 2 * truncGeomSum m x - (1 - x) * truncGeomSum m x := by rw [h]
      _ = (1 + x) * truncGeomSum m x := by noncomm_ring
  have h2 : nilCayley m (-x) = truncGeomSum m (-x) * (1 - x) := by
    have h := hF.geomSum_mul_sub hnx
    rw [nilCayley]
    have hc : (2 : R) * truncGeomSum m (-x) = truncGeomSum m (-x) * 2 := by
      rw [two_mul, mul_two]
    calc 2 * truncGeomSum m (-x) - 1 = truncGeomSum m (-x) * 2 - truncGeomSum m (-x) * (1 - -x) := by
          rw [h, hc]
      _ = truncGeomSum m (-x) * (1 - x) := by noncomm_ring
  have hcomm : (1 - x) * (1 + x) = (1 + x) * (1 - x) := by noncomm_ring
  have h3 : truncGeomSum m (-x) * (1 + x) = 1 := by
    have h := hF.geomSum_mul_sub hnx
    rwa [sub_neg_eq_add] at h
  rw [h1, h2, mul_assoc, ← mul_assoc (1 - x), hcomm, mul_assoc, hF.sub_mul_geomSum hx, mul_one,
    h3]

variable [Invertible (2 : R)]

omit hF in
theorem two_mul_mul_invOf (a : R) : 2 * a * ⅟2 = a := by
  have hc : (2 : R) * a = a * 2 := by rw [two_mul, mul_two]
  rw [hc, mul_invOf_cancel_right]

theorem mul_invOf_two_mem (h2 : ⅟(2 : R) ∈ F 0) {k : ℕ} {x : R} (hx : x ∈ F k) :
    x * ⅟2 ∈ F k := by
  simpa using hF.mul_mem hx h2

theorem cayleyArg_mem (h2 : ⅟(2 : R) ∈ F 0) {u : R} (hu : u - 1 ∈ F 1) :
    (1 - u) * ⅟2 ∈ F 1 :=
  hF.mul_invOf_two_mem h2 (IsNilpotentFiltration.one_sub_mem hu)

theorem cayleyInv_mem (h2 : ⅟(2 : R) ∈ F 0) {u : R} (hu : u - 1 ∈ F 1) :
    nilCayleyInv m u ∈ F 1 := by
  rw [nilCayleyInv, ← neg_sub]
  exact neg_mem (hF.geomSum_sub_one_mem (hF.cayleyArg_mem h2 hu))

theorem cayleyInv_cayley {x : R} (hx : x ∈ F 1) :
    nilCayleyInv m (nilCayley m x) = x := by
  have hz : (1 - nilCayley m x) * ⅟2 = 1 - truncGeomSum m x := by
    have he : 1 - nilCayley m x = 2 * (1 - truncGeomSum m x) := by
      rw [nilCayley]
      noncomm_ring
    rw [he, IsNilpotentFiltration.two_mul_mul_invOf]
  have hmem : 1 - truncGeomSum m x ∈ F 1 := IsNilpotentFiltration.one_sub_mem (hF.geomSum_sub_one_mem hx)
  have hg : truncGeomSum m (1 - truncGeomSum m x) = 1 - x := by
    apply hF.geomSum_eq_of_mul hmem
    rw [sub_sub_cancel, hF.geomSum_mul_sub hx]
  rw [nilCayleyInv, hz, hg, sub_sub_cancel]

theorem cayley_cayleyInv (h2 : ⅟(2 : R) ∈ F 0) {u : R} (hu : u - 1 ∈ F 1) :
    nilCayley m (nilCayleyInv m u) = u := by
  set z := (1 - u) * ⅟2 with hz
  have hzm : z ∈ F 1 := hF.cayleyArg_mem h2 hu
  have hmem : 1 - truncGeomSum m z ∈ F 1 := IsNilpotentFiltration.one_sub_mem (hF.geomSum_sub_one_mem hzm)
  have hg : truncGeomSum m (1 - truncGeomSum m z) = 1 - z := by
    apply hF.geomSum_eq_of_mul hmem
    rw [sub_sub_cancel, hF.geomSum_mul_sub hzm]
  have h2z : 2 * z = 1 - u := by
    rw [hz, ← mul_assoc, IsNilpotentFiltration.two_mul_mul_invOf]
  rw [nilCayley, nilCayleyInv, ← hz, hg, mul_sub, mul_one, h2z, ← one_add_one_eq_two]
  abel

/-- The inverse Cayley transform is linear to first order along the filtration. -/
theorem cayleyInv_sub_cayleyInv_sub_mem (h2 : ⅟(2 : R) ∈ F 0) {k : ℕ} {u v : R}
    (hu : u - 1 ∈ F 1) (hv : v - 1 ∈ F 1) (huv : u - v ∈ F k) :
    nilCayleyInv m u - nilCayleyInv m v - (u - v) * ⅟2 ∈ F (k + 1) := by
  have hzu := hF.cayleyArg_mem h2 hu
  have hzv := hF.cayleyArg_mem h2 hv
  have he : nilCayleyInv m u - nilCayleyInv m v =
      truncGeomSum m ((1 - v) * ⅟2) * ((u - v) * ⅟2) * truncGeomSum m ((1 - u) * ⅟2) := by
    rw [nilCayleyInv, nilCayleyInv, sub_sub_sub_cancel_left, hF.geomSum_sub_geomSum hzv hzu]
    congr 2
    rw [← sub_mul]
    congr 1
    abel
  rw [he]
  exact hF.mul_mul_sub_mem (hF.geomSum_sub_one_mem hzv) (hF.geomSum_sub_one_mem hzu)
    (hF.mul_invOf_two_mem h2 huv)

theorem sub_mem_of_cayleyInv_sub_mem (h2 : ⅟(2 : R) ∈ F 0) {k : ℕ} {u v : R}
    (hu : u - 1 ∈ F 1) (hv : v - 1 ∈ F 1) (h : nilCayleyInv m u - nilCayleyInv m v ∈ F k) :
    u - v ∈ F k := by
  have h' := hF.cayley_sub_cayley_mem (hF.cayleyInv_mem h2 hu) (hF.cayleyInv_mem h2 hv) h
  rwa [hF.cayley_cayleyInv h2 hu, hF.cayley_cayleyInv h2 hv] at h'

omit [Invertible (2 : R)] in
theorem mul_sub_one_mem {u v : R} (hu : u - 1 ∈ F 1) (hv : v - 1 ∈ F 1) : u * v - 1 ∈ F 1 := by
  have he : u * v - 1 = (u - 1) * (v - 1) + (u - 1) + (v - 1) := by noncomm_ring
  rw [he]
  exact add_mem (add_mem (hF.mem_of_le (by norm_num) (hF.mul_mem hu hv)) hu) hv

/-- **Triangularity of left multiplication in Cayley coordinates.** If the Cayley coordinates of
`u` and `v` agree modulo `F k`, then left multiplication by `h ∈ 1 + F 1` changes them by
amounts that agree modulo `F (k + 1)`. -/
theorem cayleyInv_mul_sub_mem (h2 : ⅟(2 : R) ∈ F 0) {k : ℕ} {h u v : R} (hh : h - 1 ∈ F 1)
    (hu : u - 1 ∈ F 1) (hv : v - 1 ∈ F 1) (huv : nilCayleyInv m u - nilCayleyInv m v ∈ F k) :
    (nilCayleyInv m (h * u) - nilCayleyInv m u) - (nilCayleyInv m (h * v) - nilCayleyInv m v) ∈
      F (k + 1) := by
  have hd : u - v ∈ F k := hF.sub_mem_of_cayleyInv_sub_mem h2 hu hv huv
  have hhd : h * u - h * v ∈ F k := by
    rw [← mul_sub]
    simpa using hF.mul_mul_mem hh (by simp : (1 : R) - 1 ∈ F 1) hd
  have hA := hF.cayleyInv_sub_cayleyInv_sub_mem h2 (hF.mul_sub_one_mem hh hu)
    (hF.mul_sub_one_mem hh hv) hhd
  have hB := hF.cayleyInv_sub_cayleyInv_sub_mem h2 hu hv hd
  have hC : ((h * u - h * v) - (u - v)) * ⅟2 ∈ F (k + 1) := by
    refine hF.mul_invOf_two_mem h2 ?_
    rw [← mul_sub]
    simpa using hF.mul_mul_sub_mem hh (by simp : (1 : R) - 1 ∈ F 1) hd
  have he : (nilCayleyInv m (h * u) - nilCayleyInv m u) - (nilCayleyInv m (h * v) - nilCayleyInv m v) =
      (nilCayleyInv m (h * u) - nilCayleyInv m (h * v) - (h * u - h * v) * ⅟2) -
        (nilCayleyInv m u - nilCayleyInv m v - (u - v) * ⅟2) +
        ((h * u - h * v) - (u - v)) * ⅟2 := by
    rw [sub_mul (h * u - h * v)]
    abel
  rw [he]
  exact add_mem (sub_mem hA hB) hC

end IsNilpotentFiltration

section Maps

variable [Invertible (2 : R)]

/-- Ring endomorphisms commute with the inverse Cayley transform. -/
theorem map_nilCayleyInv (φ : R →+* R) (m : ℕ) (u : R) :
    φ (nilCayleyInv m u) = nilCayleyInv m (φ u) := by
  have h2 : φ (⅟2) = ⅟2 := by
    apply (invOf_eq_left_inv _).symm
    calc φ (⅟2) * 2 = φ (⅟2) * φ 2 := by rw [map_ofNat]
      _ = 1 := by rw [← map_mul, invOf_mul_self, map_one]
  simp only [nilCayleyInv, truncGeomSum, map_sub, map_one, map_sum, map_pow, map_mul, h2]

omit [Invertible (2 : R)] in
/-- Ring endomorphisms commute with the Cayley transform. -/
theorem map_nilCayley (φ : R →+* R) (m : ℕ) (x : R) : φ (nilCayley m x) = nilCayley m (φ x) := by
  simp only [nilCayley, truncGeomSum, map_sub, map_one, map_sum, map_pow, map_mul, map_ofNat]

omit [Invertible (2 : R)] in
/-- An additive anti-endomorphism fixing `1` commutes with the Cayley transform. -/
theorem antiMap_nilCayley (σ : R →+ R) (hσ1 : σ 1 = 1) (hσmul : ∀ x y, σ (x * y) = σ y * σ x)
    (m : ℕ) (x : R) : σ (nilCayley m x) = nilCayley m (σ x) := by
  have hpow : ∀ i : ℕ, σ (x ^ i) = σ x ^ i := by
    intro i
    induction i with
    | zero => simpa using hσ1
    | succ i ih => rw [pow_succ, hσmul, ih, pow_succ']
  have h2 : ∀ y, σ (2 * y) = 2 * σ y := fun y => by rw [two_mul, map_add, two_mul]
  simp only [nilCayley, truncGeomSum, map_sub, hσ1, h2, map_sum, hpow]

end Maps

namespace IsNilpotentFiltration

variable {F : ℕ → AddSubgroup R} {m : ℕ} (hF : IsNilpotentFiltration F m)
include hF

/-- **Unitarity in Cayley coordinates.** For an additive anti-endomorphism `σ` fixing `1` and
preserving `F 1`, an element `u ∈ 1 + F 1` satisfies `u σ(u) = 1` exactly when its Cayley
coordinate satisfies `σ x = -x`. -/
theorem mul_antiMap_eq_one_iff [Invertible (2 : R)] (h2 : ⅟(2 : R) ∈ F 0) (σ : R →+ R)
    (hσ1 : σ 1 = 1) (hσmul : ∀ x y, σ (x * y) = σ y * σ x) (hσF : ∀ x ∈ F 1, σ x ∈ F 1)
    {u : R} (hu : u - 1 ∈ F 1) :
    u * σ u = 1 ↔ σ (nilCayleyInv m u) = -nilCayleyInv m u := by
  set x := nilCayleyInv m u with hxdef
  have hx : x ∈ F 1 := hF.cayleyInv_mem h2 hu
  have hux : nilCayley m x = u := hF.cayley_cayleyInv h2 hu
  have hσu : σ u = nilCayley m (σ x) := by rw [← hux, antiMap_nilCayley σ hσ1 hσmul]
  have hleft : nilCayley m (-x) * u = 1 := by rw [← hux]; exact hF.cayley_neg_mul_cayley hx
  have hright : u * nilCayley m (-x) = 1 := by
    have h := hF.cayley_neg_mul_cayley (neg_mem hx)
    rwa [neg_neg, hux] at h
  constructor
  · intro h
    have hσ : σ u = nilCayley m (-x) := by
      calc σ u = (nilCayley m (-x) * u) * σ u := by rw [hleft, one_mul]
        _ = nilCayley m (-x) := by rw [mul_assoc, h, mul_one]
    have h' := congrArg (nilCayleyInv m) (hσu.symm.trans hσ)
    rwa [hF.cayleyInv_cayley (hσF x hx), hF.cayleyInv_cayley (neg_mem hx)] at h'
  · intro h
    rw [hσu, h, hright]

end IsNilpotentFiltration

end Langlands.Algebra
