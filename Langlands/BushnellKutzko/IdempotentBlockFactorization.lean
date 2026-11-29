import Mathlib.RingTheory.Idempotents
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.NoncommRing

/-! # Unipotent and Levi subgroups of an ordered family of idempotents

For a complete family `ε 0, …, ε (n - 1)` of orthogonal idempotents of a ring `A`, this file
defines the block upper unipotent, block lower unipotent and block Levi subgroups of `Aˣ`
and proves an Iwahori factorization `P = (P ∩ U) (P ∩ M) (P ∩ U⁻)` for every group of the form
`P = {g | g - 1 ∈ I}` attached to a multiplicatively closed additive subgroup `I` which is
stable under multiplication by the `ε i` on both sides and for which every `1 + x`, `x ∈ I`, is
a unit.
-/

open Finset

namespace Langlands.BushnellKutzko.IdempotentBlocks

variable {A : Type*} [Ring A] {n : ℕ}

section Grading

/-- `x` is block upper triangular of height at least `m`: its blocks `ε i * x * ε j` vanish
whenever `j < i + m`. Height one means strictly upper triangular. -/
def UpperFrom (ε : Fin n → A) (m : ℕ) (x : A) : Prop :=
  ∀ i j : Fin n, (j : ℕ) < i + m → ε i * x * ε j = 0

variable {ε : Fin n → A}

theorem UpperFrom.mono {a b : ℕ} {x : A} (hx : UpperFrom ε a x) (hba : b ≤ a) :
    UpperFrom ε b x :=
  fun i j hij => hx i j (by omega)

theorem upperFrom_zero_mem (m : ℕ) : UpperFrom ε m 0 := by
  intro i j _
  simp

theorem UpperFrom.add {m : ℕ} {x y : A} (hx : UpperFrom ε m x) (hy : UpperFrom ε m y) :
    UpperFrom ε m (x + y) := by
  intro i j hij
  rw [mul_add, add_mul, hx i j hij, hy i j hij, add_zero]

theorem UpperFrom.neg {m : ℕ} {x : A} (hx : UpperFrom ε m x) : UpperFrom ε m (-x) := by
  intro i j hij
  rw [mul_neg, neg_mul, hx i j hij, neg_zero]

theorem UpperFrom.sub {m : ℕ} {x y : A} (hx : UpperFrom ε m x) (hy : UpperFrom ε m y) :
    UpperFrom ε m (x - y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

theorem UpperFrom.sum {m : ℕ} {ι : Type*} (s : Finset ι) {x : ι → A}
    (hx : ∀ k ∈ s, UpperFrom ε m (x k)) : UpperFrom ε m (∑ k ∈ s, x k) := by
  intro i j hij
  rw [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_eq_zero fun k hk => hx k hk i j hij

variable (hε : CompleteOrthogonalIdempotents ε)
include hε

/-- Every element is the sum of its blocks. -/
theorem sum_blocks (x : A) : ∑ i, ∑ j, ε i * x * ε j = x := by
  have h : (∑ i, ε i) * x * (∑ j, ε j) = x := by rw [hε.complete, one_mul, mul_one]
  rw [Finset.sum_mul, Finset.sum_mul] at h
  simp_rw [Finset.mul_sum] at h
  exact h

theorem upperFrom_zero_one : UpperFrom ε 0 1 := by
  intro i j hij
  rw [mul_one]
  exact hε.ortho (fun h => by rw [h] at hij; omega)

theorem UpperFrom.mul {a b : ℕ} {x y : A} (hx : UpperFrom ε a x) (hy : UpperFrom ε b y) :
    UpperFrom ε (a + b) (x * y) := by
  intro i j hij
  have h : ε i * (x * y) * ε j = ∑ k, (ε i * x * ε k) * (ε k * y * ε j) := by
    have hk : ∀ k, (ε i * x * ε k) * (ε k * y * ε j) = ε i * x * ε k * y * ε j := by
      intro k
      simp only [mul_assoc, ← mul_assoc (ε k) (ε k), (hε.idem k).eq]
    simp_rw [hk]
    rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum, hε.complete, mul_one]
    simp only [mul_assoc]
  rw [h]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hk : (k : ℕ) < i + a
  · rw [hx i k hk, zero_mul]
  · rw [hy k j (by omega), mul_zero]

theorem eq_zero_of_upperFrom {x : A} (hx : UpperFrom ε n x) : x = 0 := by
  rw [← sum_blocks hε x]
  exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => hx i j (by omega)

theorem upperFrom_pow {x : A} (hx : UpperFrom ε 1 x) (k : ℕ) : UpperFrom ε k (x ^ k) := by
  induction k with
  | zero => simpa using upperFrom_zero_one hε
  | succ k ih => rw [pow_succ]; exact ih.mul hε hx

theorem pow_eq_zero_of_upperFrom_one {x : A} (hx : UpperFrom ε 1 x) : x ^ n = 0 :=
  eq_zero_of_upperFrom hε (upperFrom_pow hε hx n)

/-- The inverse of a unit `g` with `g - 1` strictly upper triangular is upper triangular, and
`g⁻¹ - 1` is strictly upper triangular. -/
theorem upperFrom_inv_sub_one {g : Aˣ} (hg : UpperFrom ε 1 ((g : A) - 1)) :
    UpperFrom ε 1 (((g⁻¹ : Aˣ) : A) - 1) := by
  set x := (g : A) - 1 with hx
  have hgx : (g : A) = 1 - -x := by rw [hx]; abel
  have hinv : ((g⁻¹ : Aˣ) : A) = ∑ k ∈ range n, (-x) ^ k := by
    have h : (g : A) * ∑ k ∈ range n, (-x) ^ k = 1 := by
      rw [hgx, mul_neg_geom_sum, neg_pow, pow_eq_zero_of_upperFrom_one hε hg, mul_zero, sub_zero]
    calc ((g⁻¹ : Aˣ) : A) = ((g⁻¹ : Aˣ) : A) * ((g : A) * ∑ k ∈ range n, (-x) ^ k) := by
          rw [h, mul_one]
      _ = ∑ k ∈ range n, (-x) ^ k := by rw [← mul_assoc, Units.inv_mul, one_mul]
  have hup : UpperFrom ε 0 ((g⁻¹ : Aˣ) : A) := by
    rw [hinv]
    exact UpperFrom.sum _ fun k _ => (upperFrom_pow hε hg.neg k).mono (Nat.zero_le k)
  have h : ((g⁻¹ : Aˣ) : A) - 1 = -(x * ((g⁻¹ : Aˣ) : A)) := by
    rw [hx, sub_mul, Units.mul_inv, one_mul]
    abel
  rw [h]
  exact (hg.mul hε hup).neg

end Grading

variable {ε : Fin n → A}

/-- The reversed family `ε ∘ Fin.rev` is again complete and orthogonal. -/
theorem _root_.CompleteOrthogonalIdempotents.finRev {ε : Fin n → A}
    (hε : CompleteOrthogonalIdempotents ε) :
    CompleteOrthogonalIdempotents (fun i => ε (Fin.rev i)) :=
  (CompleteOrthogonalIdempotents.equiv Fin.revPerm).2 hε

section Subgroups

/-- The block upper unipotent subgroup: units `g` with `g - 1` strictly block upper
triangular. -/
def upperUnipotent (hε : CompleteOrthogonalIdempotents ε) : Subgroup Aˣ where
  carrier := {g | UpperFrom ε 1 ((g : A) - 1)}
  one_mem' := by
    change UpperFrom ε 1 ((1 : A) - 1)
    rw [sub_self]
    exact upperFrom_zero_mem 1
  mul_mem' {g h} hg hh := by
    change UpperFrom ε 1 ((g : A) - 1) at hg
    change UpperFrom ε 1 ((h : A) - 1) at hh
    change UpperFrom ε 1 (((g * h : Aˣ) : A) - 1)
    have e : ((g * h : Aˣ) : A) - 1 = ((g : A) - 1) * ((h : A) - 1) + ((g : A) - 1) +
        ((h : A) - 1) := by
      rw [Units.val_mul]
      noncomm_ring
    rw [e]
    exact (((hg.mul hε hh).mono (by omega)).add hg).add hh
  inv_mem' {g} hg := upperFrom_inv_sub_one hε hg

/-- The block lower unipotent subgroup: the block upper unipotent subgroup of the reversed
family. -/
def lowerUnipotent (hε : CompleteOrthogonalIdempotents ε) : Subgroup Aˣ :=
  upperUnipotent hε.finRev

/-- The block Levi subgroup: units commuting with every `ε i`. -/
def blockLevi (ε : Fin n → A) : Subgroup Aˣ where
  carrier := {g | ∀ i, Commute (g : A) (ε i)}
  one_mem' i := Commute.one_left _
  mul_mem' hg hh i := by
    rw [Units.val_mul]
    exact (hg i).mul_left (hh i)
  inv_mem' hg i := (hg i).units_inv_left

variable (hε : CompleteOrthogonalIdempotents ε)

theorem mem_upperUnipotent {g : Aˣ} :
    g ∈ upperUnipotent hε ↔ ∀ i j, j ≤ i → ε i * ((g : A) - 1) * ε j = 0 := by
  change UpperFrom ε 1 _ ↔ _
  exact ⟨fun h i j hij => h i j (by rw [Fin.le_def] at hij; omega),
    fun h i j hij => h i j (by rw [Fin.le_def]; omega)⟩

theorem mem_lowerUnipotent {g : Aˣ} :
    g ∈ lowerUnipotent hε ↔ ∀ i j, i ≤ j → ε i * ((g : A) - 1) * ε j = 0 := by
  rw [lowerUnipotent, mem_upperUnipotent]
  constructor
  · intro h i j hij
    have := h (Fin.rev i) (Fin.rev j) (Fin.rev_le_rev.2 hij)
    simpa only [Fin.rev_rev] using this
  · intro h i j hij
    exact h (Fin.rev i) (Fin.rev j) (Fin.rev_le_rev.2 hij)

theorem mem_blockLevi {g : Aˣ} : g ∈ blockLevi ε ↔ ∀ i, Commute (g : A) (ε i) :=
  Iff.rfl

/-- Conjugation by a unit commuting with every `ε i` preserves block upper triangularity of
any height. -/
theorem upperFrom_conj_of_commute {m : ℕ} {x : A} (hx : UpperFrom ε m x) {c : Aˣ}
    (hc : ∀ i, Commute (c : A) (ε i)) : UpperFrom ε m ((c : A) * x * ((c⁻¹ : Aˣ) : A)) := by
  intro i j hij
  have hci : ε i * (c : A) = (c : A) * ε i := ((hc i).eq).symm
  have hcj : ((c⁻¹ : Aˣ) : A) * ε j = ε j * ((c⁻¹ : Aˣ) : A) := ((hc j).units_inv_left).eq
  calc ε i * ((c : A) * x * ((c⁻¹ : Aˣ) : A)) * ε j =
      (ε i * (c : A)) * x * (((c⁻¹ : Aˣ) : A) * ε j) := by simp only [mul_assoc]
    _ = (c : A) * (ε i * x * ε j) * ((c⁻¹ : Aˣ) : A) := by
      rw [hci, hcj]; simp only [mul_assoc]
    _ = 0 := by rw [hx i j hij, mul_zero, zero_mul]

theorem conj_mem_upperUnipotent {c g : Aˣ} (hc : c ∈ blockLevi ε) (hg : g ∈ upperUnipotent hε) :
    c * g * c⁻¹ ∈ upperUnipotent hε := by
  change UpperFrom ε 1 (((c * g * c⁻¹ : Aˣ) : A) - 1)
  have e : ((c * g * c⁻¹ : Aˣ) : A) - 1 = (c : A) * ((g : A) - 1) * ((c⁻¹ : Aˣ) : A) := by
    simp only [Units.val_mul, mul_sub, sub_mul, mul_one, Units.mul_inv]
  rw [e]
  exact upperFrom_conj_of_commute hg hc

theorem conj_mem_lowerUnipotent {c g : Aˣ} (hc : c ∈ blockLevi ε) (hg : g ∈ lowerUnipotent hε) :
    c * g * c⁻¹ ∈ lowerUnipotent hε :=
  conj_mem_upperUnipotent hε.finRev (fun i => hc (Fin.rev i)) hg

end Subgroups

section Factorization

variable {P : Subgroup Aˣ} {I : AddSubgroup A}

/-- **One elimination step.** Let `P = 1 + I` as in `hP`, with `I` closed under multiplication
and `1 + x` a unit for `x ∈ I`. Let `e, p, f` be orthogonal idempotents with sum `1` such that
`I` is preserved by left and right multiplication by `e` and by `p` (`heI`, `hpI`), and let
`m ∈ P` commute with `f`. Pivoting on the corner `p m p` gives `u, l ∈ P` with `u - 1` in the
corner `e A p` and `l - 1` in the corner `p A e` such that `u⁻¹ m l⁻¹` commutes with `p`. -/
theorem exists_elimination_step (hP : ∀ g : Aˣ, g ∈ P ↔ (g : A) - 1 ∈ I)
    (hmul : ∀ x ∈ I, ∀ y ∈ I, x * y ∈ I) (hunit : ∀ x ∈ I, IsUnit (1 + x))
    {e p f : A} (hsum : e + p + f = 1) (hee : e * e = e) (hpp : p * p = p)
    (hep : e * p = 0) (hpe : p * e = 0) (hpf : p * f = 0) (hfp : f * p = 0)
    (heI : ∀ x ∈ I, e * x ∈ I ∧ x * e ∈ I) (hpI : ∀ x ∈ I, p * x ∈ I ∧ x * p ∈ I)
    {m : Aˣ} (hm : m ∈ P) (hmf : Commute (m : A) f) :
    ∃ u ∈ P, ∃ l ∈ P, (u : A) - 1 = e * ((u : A) - 1) * p ∧
      (l : A) - 1 = p * ((l : A) - 1) * e ∧ Commute ((u⁻¹ * m * l⁻¹ : Aˣ) : A) p := by
  set M : A := (m : A) with hM
  have hmI : M - 1 ∈ I := (hP m).1 hm
  -- the pivot `p m p = p v` with `v = 1 + p (m - 1) p`
  obtain ⟨x, hx⟩ : ∃ x : A, x = p * (M - 1) * p := ⟨_, rfl⟩
  have hxI : x ∈ I := by rw [hx]; exact (hpI _ (hpI _ hmI).1).2
  obtain ⟨v, hv⟩ := hunit x hxI
  have hvP : v ∈ P := (hP v).2 (by rw [hv, add_sub_cancel_left]; exact hxI)
  obtain ⟨w, hw⟩ : ∃ w : A, w = ((v⁻¹ : Aˣ) : A) := ⟨_, rfl⟩
  have hyI : w - 1 ∈ I := by rw [hw]; exact (hP _).1 (P.inv_mem hvP)
  have hpx : p * x = x := by rw [hx, ← mul_assoc, ← mul_assoc, hpp]
  have hxp : x * p = x := by rw [hx, mul_assoc, hpp]
  have hvp : (v : A) * p = p * (v : A) := by
    rw [hv, add_mul, mul_add, one_mul, mul_one, hpx, hxp]
  have hwp : w * p = p * w := by
    rw [hw]
    exact (Commute.units_inv_left (u := v) (a := p) hvp).eq
  have hvw : (v : A) * w = 1 := by rw [hw]; exact Units.mul_inv v
  have hwv : w * (v : A) = 1 := by rw [hw]; exact Units.inv_mul v
  have hpmp : p * M * p = p * (v : A) := by
    rw [hv, mul_add, mul_one, hpx, hx, mul_sub, sub_mul, mul_one, hpp]
    abel
  -- multiplication by `w` preserves `I`
  have hwI : ∀ t ∈ I, t * w ∈ I ∧ w * t ∈ I := by
    intro t ht
    have h1 : t * w = t + t * (w - 1) := by noncomm_ring
    have h2 : w * t = t + (w - 1) * t := by noncomm_ring
    exact ⟨h1 ▸ I.add_mem ht (hmul _ ht _ hyI), h2 ▸ I.add_mem ht (hmul _ hyI _ ht)⟩
  have hpw_e : w * p * e = 0 := by rw [mul_assoc, hpe, mul_zero]
  have he_wp : e * (w * p) = 0 := by rw [hwp, ← mul_assoc, hep, zero_mul]
  have hwpp : w * p * p = w * p := by rw [mul_assoc, hpp]
  have hpw : p * (w * p) = w * p := by rw [← mul_assoc, ← hwp, mul_assoc, hpp]
  -- `(w p) (p m p) = p` and `(p m p) (w p) = p`
  have hwa : w * p * (p * M * p) = p := by
    calc w * p * (p * M * p) = w * p * (p * (v : A)) := by rw [hpmp]
      _ = (w * p * p) * (v : A) := by simp only [mul_assoc]
      _ = p * (w * (v : A)) := by rw [hwpp, hwp, mul_assoc]
      _ = p := by rw [hwv, mul_one]
  have hap : p * M * p * (w * p) = p := by
    calc p * M * p * (w * p) = p * (v : A) * (w * p) := by rw [hpmp]
      _ = p * ((v : A) * w) * p := by simp only [mul_assoc]
      _ = p := by rw [hvw, mul_one, hpp]
  -- the corner pieces
  obtain ⟨z, hz⟩ : ∃ z : A, z = e * M * p * (w * p) := ⟨_, rfl⟩
  obtain ⟨z', hz'⟩ : ∃ z' : A, z' = w * p * M * e := ⟨_, rfl⟩
  have hzz : z * z = 0 := by
    rw [hz]
    calc e * M * p * (w * p) * (e * M * p * (w * p)) =
        e * M * p * (w * p * e) * M * p * (w * p) := by simp only [mul_assoc]
      _ = 0 := by rw [hpw_e]; simp
  have hz'z' : z' * z' = 0 := by
    rw [hz']
    calc w * p * M * e * (w * p * M * e) = w * p * M * (e * (w * p)) * M * e := by
          simp only [mul_assoc]
      _ = 0 := by rw [he_wp]; simp
  have hzI : z ∈ I := by
    have h : z = (e * (M - 1) * p * w) * p := by
      rw [hz, mul_sub, sub_mul, mul_one, hep, sub_zero]; simp only [mul_assoc]
    rw [h]
    exact (hpI _ (hwI _ (hpI _ (heI _ hmI).1).2).1).2
  have hz'I : z' ∈ I := by
    have h : z' = w * (p * ((M - 1) * e)) := by
      rw [hz', sub_mul, one_mul, mul_sub, hpe, sub_zero]; simp only [mul_assoc]
    rw [h]
    refine (hwI _ ?_).2
    rw [← mul_assoc]
    exact (heI _ (hpI _ hmI).1).2
  let u : Aˣ := ⟨1 + z, 1 - z, by rw [mul_sub, mul_one, add_mul, one_mul, hzz]; abel,
    by rw [sub_mul, one_mul, mul_add, mul_one, hzz]; abel⟩
  let l : Aˣ := ⟨1 + z', 1 - z', by rw [mul_sub, mul_one, add_mul, one_mul, hz'z']; abel,
    by rw [sub_mul, one_mul, mul_add, mul_one, hz'z']; abel⟩
  have hu1 : (u : A) - 1 = z := by change 1 + z - 1 = z; abel
  have hl1 : (l : A) - 1 = z' := by change 1 + z' - 1 = z'; abel
  have huinv : ((u⁻¹ : Aˣ) : A) = 1 - z := rfl
  have hlinv : ((l⁻¹ : Aˣ) : A) = 1 - z' := rfl
  refine ⟨u, (hP u).2 (hu1 ▸ hzI), l, (hP l).2 (hl1 ▸ hz'I), ?_, ?_, ?_⟩
  · rw [hu1, hz]
    calc e * M * p * (w * p) = (e * e) * M * p * ((w * p) * p) := by rw [hee, hwpp]
      _ = e * (e * M * p * (w * p)) * p := by simp only [mul_assoc]
  · rw [hl1, hz']
    calc w * p * M * e = (p * (w * p)) * M * (e * e) := by rw [hpw, hee]
      _ = p * (w * p * M * e) * e := by simp only [mul_assoc]
  · -- `m' p = p m p = p m'`
    have hfm : f * M * p = 0 := by rw [← hmf.eq, mul_assoc, hfp, mul_zero]
    have hpmf : p * M * f = 0 := by rw [mul_assoc, hmf.eq, ← mul_assoc, hpf, zero_mul]
    have hMp : M * p = e * M * p + p * M * p := by
      calc M * p = (e + p + f) * M * p := by rw [hsum, one_mul]
        _ = e * M * p + p * M * p := by rw [add_mul, add_mul, add_mul, add_mul, hfm, add_zero]
    have hpM : p * M = p * M * e + p * M * p := by
      calc p * M = p * M * (e + p + f) := by rw [hsum, mul_one]
        _ = p * M * e + p * M * p := by rw [mul_add, mul_add, hpmf, add_zero]
    have hleft : ((u⁻¹ * m * l⁻¹ : Aˣ) : A) * p = p * M * p := by
      have h1 : (1 - z') * p = p := by
        rw [sub_mul, one_mul, hz', mul_assoc, hep, mul_zero, sub_zero]
      have h3 : z * (e * M * p) = 0 := by
        rw [hz]
        calc e * M * p * (w * p) * (e * M * p) = e * M * p * (w * p * e) * M * p := by
              simp only [mul_assoc]
          _ = 0 := by rw [hpw_e]; simp
      have h4 : z * (p * M * p) = e * M * p := by
        rw [hz, mul_assoc (e * M * p), hwa, mul_assoc, hpp]
      have h2 : z * (M * p) = e * M * p := by
        calc z * (M * p) = z * (e * M * p + p * M * p) := by rw [← hMp]
          _ = e * M * p := by rw [mul_add, h3, h4, zero_add]
      calc ((u⁻¹ * m * l⁻¹ : Aˣ) : A) * p = (1 - z) * M * ((1 - z') * p) := by
            rw [Units.val_mul, Units.val_mul, huinv, hlinv, ← hM, mul_assoc]
        _ = M * p - z * (M * p) := by rw [h1, sub_mul, one_mul, sub_mul, mul_assoc]
        _ = p * M * p := by rw [h2, sub_eq_iff_eq_add']; exact hMp
    have hright : p * ((u⁻¹ * m * l⁻¹ : Aˣ) : A) = p * M * p := by
      have h1 : p * (1 - z) = p := by
        rw [mul_sub, mul_one, hz]
        simp only [← mul_assoc, hpe, zero_mul, sub_zero]
      have h3 : p * M * e * z' = 0 := by
        rw [hz']
        calc p * M * e * (w * p * M * e) = p * M * (e * (w * p)) * M * e := by
              simp only [mul_assoc]
          _ = 0 := by rw [he_wp]; simp
      have h4 : p * M * p * z' = p * M * e := by
        rw [hz']
        calc p * M * p * (w * p * M * e) = (p * M * p * (w * p)) * M * e := by
              simp only [mul_assoc]
          _ = p * M * e := by rw [hap]
      have h2 : p * M * z' = p * M * e := by
        calc p * M * z' = (p * M * e + p * M * p) * z' := by rw [← hpM]
          _ = p * M * e := by rw [add_mul, h3, h4, zero_add]
      calc p * ((u⁻¹ * m * l⁻¹ : Aˣ) : A) = (p * (1 - z)) * M * (1 - z') := by
            rw [Units.val_mul, Units.val_mul, huinv, hlinv, ← hM]; simp only [mul_assoc]
        _ = p * M - p * M * z' := by rw [h1, mul_sub, mul_one]
        _ = p * M * p := by rw [h2, sub_eq_iff_eq_add']; exact hpM
    exact hleft.trans hright.symm

/-- The idempotents below, at and above a given index add up to `1`. -/
theorem sum_lt_add_add_sum_gt (hε : CompleteOrthogonalIdempotents ε) (k : Fin n) :
    (∑ i ∈ univ.filter (· < k), ε i) + ε k + (∑ i ∈ univ.filter (k < ·), ε i) = 1 := by
  rw [← hε.complete, Finset.sum_filter, Finset.sum_filter]
  have hk : ε k = ∑ i, if i = k then ε i else 0 := by simp
  rw [hk, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases lt_trichotomy i k with h | rfl | h
  · simp [h, h.ne, not_lt_of_gt h]
  · simp
  · simp [h, h.ne', not_lt_of_gt h]

theorem sum_mul_eq_zero_of_notMem (hε : OrthogonalIdempotents ε) {s : Finset (Fin n)}
    {k : Fin n} (hk : k ∉ s) : (∑ i ∈ s, ε i) * ε k = 0 := by
  rw [Finset.sum_mul]
  exact Finset.sum_eq_zero fun i hi => hε.ortho fun h => hk (h ▸ hi)

/-- A unit `g` with `g - 1 = a (g - 1) b` commutes with every `c` such that `c a = 0` and
`b c = 0`. -/
theorem commute_of_sub_one_eq {g a b c : A} (h : g - 1 = a * (g - 1) * b) (ha : c * a = 0)
    (hb : b * c = 0) : Commute g c := by
  have hg : g = 1 + (g - 1) := by abel
  have h1 : c * (g - 1) = 0 := by
    rw [h]; simp only [← mul_assoc]; rw [ha]; simp
  have h2 : (g - 1) * c = 0 := by rw [h, mul_assoc, hb, mul_zero]
  change g * c = c * g
  rw [hg, add_mul, mul_add, one_mul, mul_one, h1, h2]

theorem mem_upperUnipotent_of_corner (hε : CompleteOrthogonalIdempotents ε) {k : Fin n}
    {u : Aˣ} (hu : (u : A) - 1 = (∑ i ∈ univ.filter (· < k), ε i) * ((u : A) - 1) * ε k) :
    u ∈ upperUnipotent hε := by
  rw [mem_upperUnipotent]
  intro i j hji
  rw [hu]
  by_cases hj : j = k
  · rw [hj] at hji
    have h : ε i * ∑ l ∈ univ.filter (· < k), ε l = 0 :=
      hε.toOrthogonalIdempotents.mul_sum_of_notMem (by simpa using hji)
    simp only [← mul_assoc]
    rw [h]
    simp
  · have h : ε k * ε j = 0 := hε.ortho (Ne.symm hj)
    simp only [mul_assoc, h, mul_zero]

theorem mem_lowerUnipotent_of_corner (hε : CompleteOrthogonalIdempotents ε) {k : Fin n}
    {l : Aˣ} (hl : (l : A) - 1 = ε k * ((l : A) - 1) * (∑ i ∈ univ.filter (· < k), ε i)) :
    l ∈ lowerUnipotent hε := by
  rw [mem_lowerUnipotent]
  intro i j hij
  rw [hl]
  by_cases hi : i = k
  · rw [hi] at hij
    have h : (∑ l ∈ univ.filter (· < k), ε l) * ε j = 0 :=
      sum_mul_eq_zero_of_notMem hε.toOrthogonalIdempotents (by simpa using hij)
    simp only [mul_assoc]
    rw [h]
    simp
  · have h : ε i * ε k = 0 := hε.ortho hi
    simp only [← mul_assoc, h, zero_mul]

variable (hε : CompleteOrthogonalIdempotents ε) (hP : ∀ g : Aˣ, g ∈ P ↔ (g : A) - 1 ∈ I)
  (hmul : ∀ x ∈ I, ∀ y ∈ I, x * y ∈ I) (hunit : ∀ x ∈ I, IsUnit (1 + x))
  (hεI : ∀ i, ∀ x ∈ I, ε i * x ∈ I ∧ x * ε i ∈ I)
include hP hmul hunit hεI

/-- The induction behind `exists_upper_levi_lower`: for `P = 1 + I` as there and `k ≤ n`,
every `g ∈ P` that commutes with `ε i` for all `i ≥ k` is a product `u m l` with
`u ∈ P ∩ U`, `m ∈ P ∩ M` and `l ∈ P ∩ U⁻`. -/
theorem exists_upper_levi_lower_aux (k : ℕ) (hk : k ≤ n) {g : Aˣ} (hg : g ∈ P)
    (hgc : ∀ i : Fin n, k ≤ (i : ℕ) → Commute (g : A) (ε i)) :
    ∃ u ∈ P ⊓ upperUnipotent hε, ∃ m ∈ P ⊓ blockLevi ε, ∃ l ∈ P ⊓ lowerUnipotent hε,
      g = u * m * l := by
  induction k generalizing g with
  | zero =>
    exact ⟨1, one_mem _, g, Subgroup.mem_inf.2 ⟨hg, fun i => hgc i (Nat.zero_le _)⟩, 1,
      one_mem _, by simp⟩
  | succ k ih =>
    let kk : Fin n := ⟨k, by omega⟩
    have hsumI : ∀ s : Finset (Fin n), ∀ x ∈ I,
        (∑ i ∈ s, ε i) * x ∈ I ∧ x * (∑ i ∈ s, ε i) ∈ I := by
      intro s x hx
      rw [Finset.sum_mul, Finset.mul_sum]
      exact ⟨sum_mem fun i _ => (hεI i x hx).1, sum_mem fun i _ => (hεI i x hx).2⟩
    have hT : Commute (g : A) (∑ i ∈ univ.filter (kk < ·), ε i) :=
      Commute.sum_right _ _ _ fun i hi => hgc i (Fin.lt_def.1 (Finset.mem_filter.1 hi).2)
    have ho := hε.toOrthogonalIdempotents
    obtain ⟨u, huP, l, hlP, hu, hl, hc⟩ := exists_elimination_step hP hmul hunit
      (sum_lt_add_add_sum_gt hε kk) ho.isIdempotentElem_sum.eq (hε.idem kk).eq
      (sum_mul_eq_zero_of_notMem ho (by simp)) (ho.mul_sum_of_notMem (by simp))
      (ho.mul_sum_of_notMem (by simp)) (sum_mul_eq_zero_of_notMem ho (by simp))
      (hsumI _) (hεI kk) hg hT
    -- `u` and `l` commute with the idempotents above `kk`
    have hcu : ∀ i : Fin n, kk < i → Commute (u : A) (ε i) := fun i hi =>
      commute_of_sub_one_eq hu (ho.mul_sum_of_notMem (by simpa using hi.le))
        (hε.ortho (ne_of_lt hi))
    have hcl : ∀ i : Fin n, kk < i → Commute (l : A) (ε i) := fun i hi =>
      commute_of_sub_one_eq hl (hε.ortho (ne_of_lt hi).symm)
        (sum_mul_eq_zero_of_notMem ho (by simpa using hi.le))
    have hm'P : u⁻¹ * g * l⁻¹ ∈ P := P.mul_mem (P.mul_mem (P.inv_mem huP) hg) (P.inv_mem hlP)
    have hm'c : ∀ i : Fin n, k ≤ (i : ℕ) → Commute ((u⁻¹ * g * l⁻¹ : Aˣ) : A) (ε i) := by
      intro i hi
      rcases Nat.lt_or_eq_of_le hi with hi | hi
      · have hlt : kk < i := Fin.lt_def.2 hi
        rw [Units.val_mul, Units.val_mul]
        exact (((hcu i hlt).units_inv_left).mul_left (hgc i hi)).mul_left
          (hcl i hlt).units_inv_left
      · have : i = kk := Fin.ext hi.symm
        rw [this]
        exact hc
    obtain ⟨u', hu', m, hm, l', hl', heq⟩ := ih (by omega) hm'P hm'c
    refine ⟨u * u', Subgroup.mem_inf.2 ⟨P.mul_mem huP (Subgroup.mem_inf.1 hu').1,
      (upperUnipotent hε).mul_mem (mem_upperUnipotent_of_corner hε hu)
        (Subgroup.mem_inf.1 hu').2⟩, m, hm, l' * l,
      Subgroup.mem_inf.2 ⟨P.mul_mem (Subgroup.mem_inf.1 hl').1 hlP,
      (lowerUnipotent hε).mul_mem (Subgroup.mem_inf.1 hl').2
        (mem_lowerUnipotent_of_corner hε hl)⟩, ?_⟩
    have h : g = u * (u⁻¹ * g * l⁻¹) * l := by simp [mul_assoc]
    rw [h, heq]
    simp only [mul_assoc]

/-- **Iwahori factorization** `P = (P ∩ U) (P ∩ M) (P ∩ U⁻)` for `P = 1 + I`, where `I` is
closed under multiplication, stable under left and right multiplication by every `ε i`, and
`1 + x` is a unit for every `x ∈ I`. -/
theorem exists_upper_levi_lower {g : Aˣ} (hg : g ∈ P) :
    ∃ u ∈ P ⊓ upperUnipotent hε, ∃ m ∈ P ⊓ blockLevi ε, ∃ l ∈ P ⊓ lowerUnipotent hε,
      g = u * m * l :=
  exists_upper_levi_lower_aux hε hP hmul hunit hεI n le_rfl hg fun i hi => absurd i.isLt (by omega)

/-- **Iwahori factorization** `P = (P ∩ U⁻) (P ∩ M) (P ∩ U)` for `P = 1 + I`, under the
hypotheses of `exists_upper_levi_lower`. -/
theorem exists_lower_levi_upper {g : Aˣ} (hg : g ∈ P) :
    ∃ l ∈ P ⊓ lowerUnipotent hε, ∃ m ∈ P ⊓ blockLevi ε, ∃ u ∈ P ⊓ upperUnipotent hε,
      g = l * m * u := by
  obtain ⟨u, hu, m, hm, l, hl, h⟩ := exists_upper_levi_lower hε hP hmul hunit hεI (P.inv_mem hg)
  refine ⟨l⁻¹, inv_mem hl, m⁻¹, inv_mem hm, u⁻¹, inv_mem hu, ?_⟩
  rw [← inv_inv g, h]
  simp [mul_assoc]

end Factorization

section Diagonal

variable {ε : Fin n → A}

/-- The product of two block diagonal sums whose coefficients commute with the idempotents. -/
theorem sum_mul_sum_of_commute (hε : CompleteOrthogonalIdempotents ε) {x y : Fin n → A}
    (hx : ∀ i j, Commute (x i) (ε j)) :
    (∑ i, ε i * x i) * (∑ j, ε j * y j) = ∑ i, ε i * (x i * y i) := by
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : ∀ j, ε i * x i * (ε j * y j) = if j = i then ε i * (x i * y i) else 0 := by
    intro j
    have e : ε i * x i * (ε j * y j) = ε i * ε j * (x i * y j) := by
      rw [mul_assoc (ε i), ← mul_assoc (x i), (hx i j).eq]
      simp only [mul_assoc]
    rw [e]
    split_ifs with hji
    · subst hji
      rw [(hε.idem j).eq]
    · rw [hε.ortho (Ne.symm hji), zero_mul]
  rw [Finset.sum_congr rfl fun j _ => h j]
  simp

theorem mul_sum_of_orthogonal (hε : CompleteOrthogonalIdempotents ε) (x : Fin n → A)
    (i : Fin n) : ε i * ∑ j, ε j * x j = ε i * x i := by
  rw [Finset.mul_sum, Finset.sum_eq_single i]
  · rw [← mul_assoc, (hε.idem i).eq]
  · intro j _ hji
    rw [← mul_assoc, hε.ortho (Ne.symm hji), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ i) h

theorem sum_mul_of_orthogonal (hε : CompleteOrthogonalIdempotents ε) {x : Fin n → A}
    (hx : ∀ i j, Commute (x i) (ε j)) (i : Fin n) : (∑ j, ε j * x j) * ε i = ε i * x i := by
  rw [Finset.sum_mul, Finset.sum_eq_single i]
  · rw [mul_assoc, (hx i i).eq, ← mul_assoc, (hε.idem i).eq]
  · intro j _ hji
    rw [mul_assoc, (hx j i).eq, ← mul_assoc, hε.ortho hji, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ i) h

variable (hε : CompleteOrthogonalIdempotents ε) {t : Aˣ} (ht : ∀ i, Commute (t : A) (ε i))

/-- For a unit `t` commuting with every `ε i` and integers `a i`, the unit
`∑ i, ε i * t ^ a i`, which acts as `t ^ a i` on the `i`-th block. -/
def diagonalUnit (a : Fin n → ℤ) : Aˣ where
  val := ∑ i, ε i * ((t ^ a i : Aˣ) : A)
  inv := ∑ i, ε i * ((t ^ (-a i) : Aˣ) : A)
  val_inv := by
    rw [sum_mul_sum_of_commute hε fun i j => (ht j).units_zpow_left (a i)]
    simp only [← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one, mul_one]
    exact hε.complete
  inv_val := by
    rw [sum_mul_sum_of_commute hε fun i j => (ht j).units_zpow_left (-a i)]
    simp only [← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one, mul_one]
    exact hε.complete

theorem diagonalUnit_val (a : Fin n → ℤ) :
    (diagonalUnit hε ht a : A) = ∑ i, ε i * ((t ^ a i : Aˣ) : A) :=
  rfl

theorem diagonalUnit_inv (a : Fin n → ℤ) : (diagonalUnit hε ht a)⁻¹ = diagonalUnit hε ht (-a) :=
  Units.ext rfl

theorem mul_diagonalUnit (a : Fin n → ℤ) (i : Fin n) :
    ε i * (diagonalUnit hε ht a : A) = ε i * ((t ^ a i : Aˣ) : A) :=
  mul_sum_of_orthogonal hε _ i

theorem diagonalUnit_mul (a : Fin n → ℤ) (i : Fin n) :
    (diagonalUnit hε ht a : A) * ε i = ε i * ((t ^ a i : Aˣ) : A) :=
  sum_mul_of_orthogonal hε (fun i j => (ht j).units_zpow_left (a i)) i

theorem diagonalUnit_mem_blockLevi (a : Fin n → ℤ) : diagonalUnit hε ht a ∈ blockLevi ε :=
  fun i => (diagonalUnit_mul hε ht a i).trans (mul_diagonalUnit hε ht a i).symm

/-- The blocks of `d x d⁻¹` for `d = ∑ i, ε i * t ^ a i`. -/
theorem block_diagonalUnit_conj (a : Fin n → ℤ) (x : A) (i j : Fin n) :
    ε i * ((diagonalUnit hε ht a : A) * x * ((diagonalUnit hε ht a)⁻¹ : Aˣ)) * ε j =
      ((t ^ a i : Aˣ) : A) * (ε i * x * ε j) * ((t ^ (-a j) : Aˣ) : A) := by
  rw [diagonalUnit_inv]
  calc ε i * ((diagonalUnit hε ht a : A) * x * (diagonalUnit hε ht (-a) : A)) * ε j
      = (ε i * (diagonalUnit hε ht a : A)) * x * ((diagonalUnit hε ht (-a) : A) * ε j) := by
        simp only [mul_assoc]
    _ = (ε i * ((t ^ a i : Aˣ) : A)) * x * (ε j * ((t ^ (-a) j : Aˣ) : A)) := by
        rw [mul_diagonalUnit, diagonalUnit_mul]
    _ = _ := by
        rw [← ((ht i).units_zpow_left (a i)).eq]
        simp only [Pi.neg_apply, mul_assoc]

/-- Let `I` be an additive subgroup stable under taking blocks, under left multiplication by
`t` and under conjugation by the powers of `t`. If the blocks `ε i * x * ε j` of `x ∈ I`
vanish whenever `a i < a j`, then `d x d⁻¹ ∈ I` for `d = ∑ i, ε i * t ^ a i`. -/
theorem diagonalUnit_conj_mem {I : AddSubgroup A} (hIε : ∀ x ∈ I, ∀ i j, ε i * x * ε j ∈ I)
    (hIt : ∀ x ∈ I, (t : A) * x ∈ I)
    (hIconj : ∀ k : ℤ, ∀ x ∈ I, ((t ^ k : Aˣ) : A) * x * ((t ^ (-k) : Aˣ) : A) ∈ I)
    {a : Fin n → ℤ} {x : A} (hx : x ∈ I) (hxa : ∀ i j, a i < a j → ε i * x * ε j = 0) :
    (diagonalUnit hε ht a : A) * x * ((diagonalUnit hε ht a)⁻¹ : Aˣ) ∈ I := by
  have hpow : ∀ m : ℕ, ∀ y ∈ I, (t : A) ^ m * y ∈ I := by
    intro m
    induction m with
    | zero => intro y hy; simpa using hy
    | succ m ih =>
      intro y hy
      rw [pow_succ', mul_assoc]
      exact hIt _ (ih y hy)
  rw [← sum_blocks hε ((diagonalUnit hε ht a : A) * x * ((diagonalUnit hε ht a)⁻¹ : Aˣ))]
  refine I.sum_mem fun i _ => I.sum_mem fun j _ => ?_
  rw [block_diagonalUnit_conj]
  by_cases hij : a i < a j
  · rw [hxa i j hij, mul_zero, zero_mul]
    exact I.zero_mem
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, a i = m + a j := ⟨(a i - a j).toNat, by omega⟩
    have e : ((t ^ a i : Aˣ) : A) * (ε i * x * ε j) * ((t ^ (-a j) : Aˣ) : A) =
        (t : A) ^ m * (((t ^ a j : Aˣ) : A) * (ε i * x * ε j) * ((t ^ (-a j) : Aˣ) : A)) := by
      rw [hm, zpow_add, Units.val_mul, zpow_natCast, Units.val_pow_eq_pow_val]
      simp only [mul_assoc]
    rw [e]
    exact hpow m _ (hIconj (a j) _ (hIε x hx i j))

section Contraction

variable {P : Subgroup Aˣ} {I : AddSubgroup A} (hPI : ∀ g ∈ P, (g : A) - 1 ∈ I)
  (hIP : ∀ g : Aˣ, (g : A) - 1 ∈ I → ((g⁻¹ : Aˣ) : A) - 1 ∈ I → g ∈ P)
  (hIε : ∀ x ∈ I, ∀ i j, ε i * x * ε j ∈ I) (hIt : ∀ x ∈ I, (t : A) * x ∈ I)
  (hIconj : ∀ k : ℤ, ∀ x ∈ I, ((t ^ k : Aˣ) : A) * x * ((t ^ (-k) : Aˣ) : A) ∈ I)
include hPI hIP hIε hIt hIconj

theorem diagonalUnit_conj_mem_of_blocks {a : Fin n → ℤ} {g : Aˣ} (hg : g ∈ P)
    (hga : ∀ i j, a i < a j → ε i * ((g : A) - 1) * ε j = 0)
    (hgia : ∀ i j, a i < a j → ε i * (((g⁻¹ : Aˣ) : A) - 1) * ε j = 0) :
    diagonalUnit hε ht a * g * (diagonalUnit hε ht a)⁻¹ ∈ P := by
  set d := diagonalUnit hε ht a with hd
  have hconj (h : Aˣ) : ((d * h * d⁻¹ : Aˣ) : A) - 1 = (d : A) * ((h : A) - 1) * ((d⁻¹ : Aˣ) : A) := by
    simp only [Units.val_mul, mul_sub, sub_mul, mul_one, Units.mul_inv]
  apply hIP
  · rw [hconj]
    exact diagonalUnit_conj_mem hε ht hIε hIt hIconj (hPI g hg) hga
  · have hinv : (d * g * d⁻¹)⁻¹ = d * g⁻¹ * d⁻¹ := by
      simp only [mul_inv_rev, inv_inv, mul_assoc]
    rw [hinv, hconj]
    exact diagonalUnit_conj_mem hε ht hIε hIt hIconj (hPI _ (P.inv_mem hg)) hgia

/-- Let `P` and `I` be related by `g ∈ P → g - 1 ∈ I` and `g - 1, g⁻¹ - 1 ∈ I → g ∈ P`, with `I`
as in `diagonalUnit_conj_mem`. For antitone exponents, conjugation by `d = ∑ i, ε i * t ^ a i`
maps `P ∩ U` into itself. -/
theorem diagonalUnit_conj_mem_upper {a : Fin n → ℤ} (ha : Antitone a) {g : Aˣ}
    (hg : g ∈ P ⊓ upperUnipotent hε) :
    diagonalUnit hε ht a * g * (diagonalUnit hε ht a)⁻¹ ∈ P ⊓ upperUnipotent hε := by
  have hblock (h : Aˣ) (hh : h ∈ upperUnipotent hε) (i j : Fin n) (hij : a i < a j) :
      ε i * ((h : A) - 1) * ε j = 0 :=
    (mem_upperUnipotent hε).1 hh i j (not_lt.1 fun hlt => (ha hlt.le).not_gt hij)
  refine ⟨diagonalUnit_conj_mem_of_blocks hε ht hPI hIP hIε hIt hIconj hg.1
    (hblock g hg.2) (hblock _ (inv_mem hg.2)), ?_⟩
  exact conj_mem_upperUnipotent hε (diagonalUnit_mem_blockLevi hε ht a) hg.2

/-- Under the hypotheses on `P` and `I` of `diagonalUnit_conj_mem_upper`, conjugation by
`d = ∑ i, ε i * t ^ a i` maps `P ∩ M` into itself, for any exponents. -/
theorem diagonalUnit_conj_mem_levi (a : Fin n → ℤ) {g : Aˣ} (hg : g ∈ P ⊓ blockLevi ε) :
    diagonalUnit hε ht a * g * (diagonalUnit hε ht a)⁻¹ ∈ P ⊓ blockLevi ε := by
  have hblock (h : Aˣ) (hh : h ∈ blockLevi ε) (i j : Fin n) (hij : a i < a j) :
      ε i * ((h : A) - 1) * ε j = 0 := by
    have hne : i ≠ j := fun h => (lt_irrefl _) (h ▸ hij)
    have hc : Commute ((h : A) - 1) (ε i) := (hh i).sub_left (Commute.one_left _)
    rw [← hc.eq, mul_assoc, hε.ortho hne, mul_zero]
  refine ⟨diagonalUnit_conj_mem_of_blocks hε ht hPI hIP hIε hIt hIconj hg.1
    (hblock g hg.2) (hblock _ (inv_mem hg.2)), ?_⟩
  exact (blockLevi ε).mul_mem ((blockLevi ε).mul_mem (diagonalUnit_mem_blockLevi hε ht a) hg.2)
    ((blockLevi ε).inv_mem (diagonalUnit_mem_blockLevi hε ht a))

/-- Under the hypotheses on `P` and `I` of `diagonalUnit_conj_mem_upper`, for antitone
exponents, conjugation by `d⁻¹` maps `P ∩ U⁻` into itself. -/
theorem diagonalUnit_inv_conj_mem_lower {a : Fin n → ℤ} (ha : Antitone a) {g : Aˣ}
    (hg : g ∈ P ⊓ lowerUnipotent hε) :
    (diagonalUnit hε ht a)⁻¹ * g * diagonalUnit hε ht a ∈ P ⊓ lowerUnipotent hε := by
  have e : (diagonalUnit hε ht a)⁻¹ * g * diagonalUnit hε ht a =
      diagonalUnit hε ht (-a) * g * (diagonalUnit hε ht (-a))⁻¹ := by
    rw [← diagonalUnit_inv, inv_inv]
  have hblock (h : Aˣ) (hh : h ∈ lowerUnipotent hε) (i j : Fin n) (hij : (-a) i < (-a) j) :
      ε i * ((h : A) - 1) * ε j = 0 := by
    refine (mem_lowerUnipotent hε).1 hh i j (not_lt.1 fun hlt => ?_)
    have := ha hlt.le
    simp only [Pi.neg_apply, neg_lt_neg_iff] at hij
    exact this.not_gt hij
  rw [e]
  refine ⟨diagonalUnit_conj_mem_of_blocks hε ht hPI hIP hIε hIt hIconj hg.1
    (hblock g hg.2) (hblock _ (inv_mem hg.2)), ?_⟩
  exact conj_mem_lowerUnipotent hε (diagonalUnit_mem_blockLevi hε ht (-a)) hg.2

end Contraction

end Diagonal

end Langlands.BushnellKutzko.IdempotentBlocks
