import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Algebra.Basic
import Mathlib.RingTheory.Idempotents

/-! # Eigen-idempotents of an element of order dividing `m` -/

noncomputable section

namespace Langlands.GroupScheme.RootIdempotents

variable {m : ℕ} [NeZero m]

/-- In a monoid, powers of an element killed by `m` are indexed by `ZMod m` additively. -/
theorem pow_val_add {M : Type*} [Monoid M] {x : M} (hx : x ^ m = 1) (a b : ZMod m) :
    x ^ (a + b).val = x ^ a.val * x ^ b.val := by
  rw [ZMod.val_add, ← pow_add]
  conv_rhs => rw [← Nat.mod_add_div (a.val + b.val) m, pow_add, pow_mul, hx, one_pow, mul_one]

omit [NeZero m] in
theorem pow_val_zero {M : Type*} [Monoid M] (x : M) : x ^ (0 : ZMod m).val = 1 := by
  rw [ZMod.val_zero, pow_zero]

omit [NeZero m] in
theorem pow_val_one {M : Type*} [Monoid M] {x : M} (hx : x ^ m = 1) :
    x ^ (1 : ZMod m).val = x := by
  rw [ZMod.val_one_eq_one_mod]
  conv_rhs => rw [← pow_one x, ← Nat.mod_add_div 1 m, pow_add, pow_mul, hx, one_pow, mul_one]

theorem pow_val_nsmul {M : Type*} [Monoid M] {x : M} (hx : x ^ m = 1) (t : ℕ) (a : ZMod m) :
    x ^ (t • a).val = (x ^ a.val) ^ t := by
  induction t with
  | zero => rw [zero_smul, pow_val_zero, pow_zero]
  | succ t ih => rw [succ_nsmul, pow_val_add hx, ih, pow_succ]

variable {K : Type*} [Field K] {ζ : K}

/-- The character `i ↦ ζ ^ i` of `ZMod m`. -/
def rootChar (ζ : K) (i : ZMod m) : K := ζ ^ i.val

theorem rootChar_add (hζ : ζ ^ m = 1) (i j : ZMod m) :
    rootChar ζ (i + j) = rootChar ζ i * rootChar ζ j :=
  pow_val_add hζ i j

omit [NeZero m] in
@[simp]
theorem rootChar_zero : rootChar ζ (0 : ZMod m) = 1 := pow_val_zero ζ

theorem rootChar_nsmul (hζ : ζ ^ m = 1) (t : ℕ) (i : ZMod m) :
    rootChar ζ (t • i) = rootChar ζ i ^ t :=
  pow_val_nsmul hζ t i

theorem rootChar_neg_mul (hζ : ζ ^ m = 1) (i : ZMod m) : rootChar ζ (-i) * rootChar ζ i = 1 := by
  rw [← rootChar_add hζ, neg_add_cancel, rootChar_zero]

theorem rootChar_ne_zero (hζ : ζ ^ m = 1) (i : ZMod m) : rootChar ζ i ≠ 0 := by
  intro h
  have := rootChar_neg_mul hζ i
  rw [h, mul_zero] at this
  exact zero_ne_one this

theorem rootChar_ne_one (hζ : IsPrimitiveRoot ζ m) {a : ZMod m} (ha : a ≠ 0) :
    rootChar ζ a ≠ 1 := by
  intro h
  apply ha
  have hd : m ∣ a.val := (hζ.pow_eq_one_iff_dvd _).mp h
  rw [← ZMod.val_eq_zero]
  exact Nat.eq_zero_of_dvd_of_lt hd (ZMod.val_lt a)

theorem rootChar_injective (hζ : IsPrimitiveRoot ζ m) :
    Function.Injective (rootChar (m := m) ζ) := by
  intro a b h
  by_contra hab
  apply rootChar_ne_one hζ (sub_ne_zero.mpr hab)
  have e := rootChar_add hζ.pow_eq_one (a - b) b
  rw [sub_add_cancel, h] at e
  have hb := rootChar_ne_zero hζ.pow_eq_one b
  have : (rootChar ζ (a - b) - 1) * rootChar ζ b = 0 := by rw [sub_mul, ← e, one_mul, sub_self]
  rcases mul_eq_zero.mp this with h' | h'
  · exact sub_eq_zero.mp h'
  · exact absurd h' hb

/-- Orthogonality of the characters of `ZMod m`. -/
theorem sum_rootChar_mul (hζ : IsPrimitiveRoot ζ m) (a : ZMod m) :
    ∑ n : ZMod m, rootChar ζ (a * n) = if a = 0 then (m : K) else 0 := by
  split_ifs with ha
  · subst ha
    simp only [zero_mul, rootChar_zero, Finset.sum_const, Finset.card_univ, ZMod.card,
      nsmul_eq_mul, mul_one]
  · have hshift : ∑ n : ZMod m, rootChar ζ (a * n) =
        rootChar ζ a * ∑ n : ZMod m, rootChar ζ (a * n) := by
      rw [Finset.mul_sum]
      refine (Fintype.sum_equiv (Equiv.addRight 1) _ _ fun n => ?_).symm
      simp only [Equiv.coe_addRight]
      rw [mul_add, mul_one, add_comm, rootChar_add hζ.pow_eq_one]
    have h1 : (rootChar ζ a - 1) * ∑ n : ZMod m, rootChar ζ (a * n) = 0 := by
      rw [sub_mul, ← hshift, one_mul, sub_self]
    rcases mul_eq_zero.mp h1 with h | h
    · exact absurd (sub_eq_zero.mp h) (rootChar_ne_one hζ ha)
    · exact h

variable {A : Type*} [CommRing A] [Algebra K A]

/-- The idempotent `e_i = (1/m) Σ_n ζ^{-in} v^n` of an element `v` with `v ^ m = 1`: the
projection to the eigenspace of multiplication by `v` with eigenvalue `ζ ^ i`. -/
def idem (ζ : K) (v : A) (i : ZMod m) : A :=
  (m : K)⁻¹ • ∑ n : ZMod m, rootChar ζ (-(i * n)) • v ^ n.val

section

variable (hζ : IsPrimitiveRoot ζ m) (hm : (m : K) ≠ 0) {v : A} (hv : v ^ m = 1)
include hζ hv

theorem mul_idem (i : ZMod m) : v * idem ζ v i = rootChar ζ i • idem ζ v i := by
  have hstep : ∀ n : ZMod m, v * (rootChar ζ (-(i * n)) • v ^ n.val) =
      rootChar ζ (-(i * (n + 1 - 1))) • v ^ (n + 1).val := by
    intro n
    rw [add_sub_cancel_right, pow_val_add hv, pow_val_one hv, mul_smul_comm, mul_comm v]
  unfold idem
  rw [mul_smul_comm, smul_comm (rootChar ζ i) ((m : K)⁻¹)]
  congr 1
  rw [Finset.mul_sum, Finset.smul_sum]
  simp_rw [hstep]
  refine (Fintype.sum_equiv (Equiv.addRight (1 : ZMod m)) _
    (fun n => rootChar ζ (-(i * (n - 1))) • v ^ n.val) (fun n => rfl)).trans ?_
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [smul_smul, ← rootChar_add hζ.pow_eq_one]
  congr 2
  ring

theorem pow_mul_idem (n : ℕ) (i : ZMod m) :
    v ^ n * idem ζ v i = rootChar ζ i ^ n • idem ζ v i := by
  induction n with
  | zero => rw [pow_zero, one_mul, pow_zero, one_smul]
  | succ n ih => rw [pow_succ, mul_assoc, mul_idem hζ hv, mul_smul_comm, ih, smul_smul, pow_succ,
      mul_comm (rootChar ζ i ^ n)]

include hm

omit hv in
theorem sum_idem : ∑ i : ZMod m, idem ζ v i = 1 := by
  unfold idem
  rw [← Finset.smul_sum, Finset.sum_comm]
  simp_rw [← Finset.sum_smul]
  have h : ∀ n : ZMod m, ∑ i : ZMod m, rootChar ζ (-(i * n)) = if n = 0 then (m : K) else 0 := by
    intro n
    have e : ∀ i : ZMod m, -(i * n) = (-n) * i := fun i => by ring
    simp_rw [e]
    rw [sum_rootChar_mul hζ]
    simp only [neg_eq_zero]
  simp_rw [h, ite_smul, zero_smul]
  rw [Finset.sum_ite_eq' Finset.univ (0 : ZMod m), ite_eq_left (Finset.mem_univ _), pow_val_zero,
    smul_smul, inv_mul_cancel₀ hm, one_smul]

theorem idem_mul_idem (i j : ZMod m) :
    idem ζ v i * idem ζ v j = if i = j then idem ζ v j else 0 := by
  conv_lhs => rw [idem]
  rw [smul_mul_assoc, Finset.sum_mul]
  simp_rw [smul_mul_assoc, pow_mul_idem hζ hv, smul_smul]
  rw [← Finset.sum_smul, smul_smul]
  have h : ∀ n : ZMod m, rootChar ζ (-(i * n)) * rootChar ζ j ^ n.val =
      rootChar ζ ((j - i) * n) := by
    intro n
    rw [← rootChar_nsmul hζ.pow_eq_one, ← rootChar_add hζ.pow_eq_one, nsmul_eq_mul,
      ZMod.natCast_zmod_val]
    congr 1
    ring
  simp_rw [h]
  rw [sum_rootChar_mul hζ]
  by_cases hij : i = j
  · rw [ite_eq_left (sub_eq_zero.mpr hij.symm), ite_eq_left hij, inv_mul_cancel₀ hm, one_smul]
  · rw [ite_eq_right (sub_ne_zero.mpr (Ne.symm hij)), ite_eq_right hij, mul_zero, zero_smul]

theorem idem_mul_self (i : ZMod m) : idem ζ v i * idem ζ v i = idem ζ v i := by
  rw [idem_mul_idem hζ hm hv, ite_eq_left rfl]

theorem isIdempotentElem_idem (i : ZMod m) : IsIdempotentElem (idem ζ v i) :=
  idem_mul_self hζ hm hv i

/-- The idempotents `e_i`, for `i ∈ ℤ/m`, form a complete orthogonal family. -/
theorem completeOrthogonalIdempotents_idem :
    CompleteOrthogonalIdempotents (idem (m := m) ζ v) where
  idem := isIdempotentElem_idem hζ hm hv
  ortho i j hij := by
    change idem ζ v i * idem ζ v j = 0
    rw [idem_mul_idem hζ hm hv, ite_eq_right hij]
  complete := sum_idem hζ hm

/-- An eigen-idempotent of `v` of eigenvalue `ζ ^ r` lies below `e_r` and is orthogonal to the
other `e_i`. -/
theorem idem_mul_of_mul_eq {e : A} {r : ZMod m} (he : v * e = rootChar ζ r • e) (i : ZMod m) :
    idem ζ v i * e = if i = r then e else 0 := by
  have hzero : ∀ i, i ≠ r → idem ζ v i * e = 0 := by
    intro i hi
    have h1 : v * (idem ζ v i * e) = rootChar ζ i • (idem ζ v i * e) := by
      rw [← mul_assoc, mul_idem hζ hv, smul_mul_assoc]
    have h2 : v * (idem ζ v i * e) = rootChar ζ r • (idem ζ v i * e) := by
      rw [mul_left_comm, he, mul_smul_comm]
    have h3 : (rootChar ζ i - rootChar ζ r) • (idem ζ v i * e) = 0 := by
      rw [sub_smul, ← h1, ← h2, sub_self]
    have hne : rootChar ζ i - rootChar ζ r ≠ 0 :=
      sub_ne_zero.mpr fun h => hi (rootChar_injective hζ h)
    calc idem ζ v i * e = (rootChar ζ i - rootChar ζ r)⁻¹ •
          ((rootChar ζ i - rootChar ζ r) • (idem ζ v i * e)) := by
          rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
      _ = 0 := by rw [h3, smul_zero]
  split_ifs with hi
  · subst hi
    calc idem ζ v i * e = ∑ j : ZMod m, idem ζ v j * e := by
          rw [Finset.sum_eq_single i (fun j _ hj => hzero j hj) (fun h => absurd
            (Finset.mem_univ i) h)]
      _ = e := by rw [← Finset.sum_mul, sum_idem hζ hm (v := v), one_mul]
  · exact hzero i hi

end

/-- The idempotents of a scalar `ζ ^ r` are `1` at `r` and `0` elsewhere. -/
theorem idem_algebraMap (hζ : IsPrimitiveRoot ζ m) (hm : (m : K) ≠ 0) (r i : ZMod m) :
    idem ζ (algebraMap K A (rootChar ζ r)) i = if i = r then 1 else 0 := by
  have hv : (algebraMap K A (rootChar ζ r)) ^ m = 1 := by
    rw [← map_pow, rootChar, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow, map_one]
  have h := idem_mul_of_mul_eq hζ hm hv (e := (1 : A)) (r := r)
    (by rw [mul_one, Algebra.algebraMap_eq_smul_one]) i
  rwa [mul_one] at h

/-- A ring map that is semilinear over a field endomorphism `σ` with `σ ζ = ζ ^ t` carries
`e_i(v)` to `e_{t i}(f v)`. -/
theorem map_idem (hζ : ζ ^ m = 1) {A' : Type*} [CommRing A'] [Algebra K A'] (f : A →+* A')
    (σ : K →+* K) (t : ℕ) (hσ : σ ζ = ζ ^ t) (hf : ∀ (c : K) (x : A), f (c • x) = σ c • f x)
    (v : A) (i : ZMod m) :
    f (idem ζ v i) = idem ζ (f v) ((t : ZMod m) * i) := by
  unfold idem
  rw [hf, map_inv₀, map_natCast, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [hf, map_pow]
  congr 1
  rw [rootChar, map_pow, hσ, ← pow_mul, mul_comm t, pow_mul]
  change rootChar ζ _ ^ t = _
  rw [← rootChar_nsmul hζ, nsmul_eq_mul]
  congr 1
  ring

end Langlands.GroupScheme.RootIdempotents
