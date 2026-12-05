import Langlands.Covering.Dual.CoverDualInstances

/-! # The congruence lattice of the Kazhdan–Patterson form

This module proves `Langlands.Covering.Dual.KazhdanPattersonCongruenceStatement`
(Gan–Gao 2018, §16.2): for `n > 0`, a vector `y ∈ ℤ^r` lies in the congruence lattice of the
polarization of the Kazhdan–Patterson form `Q_c` exactly when `n` divides every `yᵢ - yⱼ` and
`n / gcd(2cr + r - 1, n)` divides every `yᵢ`.

Write `S = ∑ yᵢ` and `B` for the polarization. Pairing with the standard basis vector `e_j`
gives `B(y, e_j) = (2c + 1) S - y_j`, and `B(y, z) = ∑_j z_j ((2c + 1) S - y_j)`, so `y` lies in
the lattice exactly when `n` divides every `(2c + 1) S - y_j`. The identity
`(2c + 1) S - y_j = (2c + 1) ∑ᵢ (yᵢ - y_j) + (2cr + r - 1) y_j` and the cancellation of
`g = gcd(m, n)` from `n ∣ m x` give both directions.
-/

namespace Langlands.Covering.Dual

open Langlands.Covering.BrylinskiDeligne

/-- For integers `m` and `n ≠ 0`, `n` divides `m x` exactly when `n / gcd(m, n)` divides `x`. -/
theorem dvd_mul_iff_ediv_gcd_dvd {m n : ℤ} (hn : n ≠ 0) (x : ℤ) :
    n ∣ m * x ↔ n / (Int.gcd m n : ℤ) ∣ x := by
  have hg0 : (Int.gcd m n : ℤ) ≠ 0 := by
    exact_mod_cast (Int.gcd_pos_of_ne_zero_right m hn).ne'
  have hgn : n / (Int.gcd m n : ℤ) * (Int.gcd m n : ℤ) = n :=
    Int.ediv_mul_cancel (Int.gcd_dvd_right m n)
  have hgm : m / (Int.gcd m n : ℤ) * (Int.gcd m n : ℤ) = m :=
    Int.ediv_mul_cancel (Int.gcd_dvd_left m n)
  constructor
  · intro h
    have hcop : IsCoprime (n / (Int.gcd m n : ℤ)) (m / (Int.gcd m n : ℤ)) := by
      rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm]
      exact Int.gcd_ediv_gcd_ediv_gcd_of_ne_zero_right hn
    refine hcop.dvd_of_dvd_mul_left ?_
    have h' : n / (Int.gcd m n : ℤ) * (Int.gcd m n : ℤ) ∣
        m / (Int.gcd m n : ℤ) * x * (Int.gcd m n : ℤ) := by
      rw [hgn, mul_right_comm, hgm]
      exact h
    exact (mul_dvd_mul_iff_right hg0).1 h'
  · intro h
    calc n = n / (Int.gcd m n : ℤ) * (Int.gcd m n : ℤ) := hgn.symm
      _ ∣ x * m := mul_dvd_mul h (Int.gcd_dvd_left m n)
      _ = m * x := mul_comm x m

/-- Pairing with a standard basis vector: `B(y, e_j) = (2c + 1)(∑ yᵢ) - y_j`. -/
theorem polarBilin_kazhdanPattersonForm_single (r : ℕ) (c : ℤ) (y : Fin r → ℤ) (j : Fin r) :
    (kazhdanPattersonForm r c).polarBilin y (Pi.single j 1) =
      (2 * c + 1) * ∑ i, y i - y j := by
  rw [polarBilin_kazhdanPattersonForm]
  simp [Pi.single_apply]

/-- `y` lies in the congruence lattice of the polarization of `Q_c` exactly when `n` divides
`(2c + 1)(∑ yᵢ) - y_j` for every `j`. -/
theorem mem_congruenceLattice_kazhdanPattersonForm_iff (r : ℕ) (c : ℤ) (n : ℕ)
    (y : Fin r → ℤ) :
    y ∈ congruenceLattice (kazhdanPattersonForm r c).polarBilin n ↔
      ∀ j : Fin r, (n : ℤ) ∣ (2 * c + 1) * ∑ i, y i - y j := by
  rw [mem_congruenceLattice]
  constructor
  · intro h j
    have hj := h (Pi.single j 1)
    rwa [polarBilin_kazhdanPattersonForm_single] at hj
  · intro h z
    have hB : (kazhdanPattersonForm r c).polarBilin y z =
        ∑ j, z j * ((2 * c + 1) * ∑ i, y i - y j) := by
      rw [polarBilin_kazhdanPattersonForm]
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      congr 1
      · ring
      · exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [hB]
    exact Finset.dvd_sum fun j _ => dvd_mul_of_dvd_right (h j) _

/-- The congruence lattice of the Kazhdan–Patterson form (Gan–Gao §16.2). -/
theorem kazhdanPattersonCongruence : KazhdanPattersonCongruenceStatement := by
  intro r c n hn y
  have hn0 : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [mem_congruenceLattice_kazhdanPattersonForm_iff]
  have hsum : ∀ j, ∑ i, (y i - y j) = ∑ i, y i - r * y j := by
    intro j
    simp [Finset.sum_sub_distrib]
  have key : ∀ j, (2 * c + 1) * ∑ i, y i - y j =
      (2 * c + 1) * ∑ i, (y i - y j) + (2 * c * r + r - 1) * y j := by
    intro j
    rw [hsum j]
    ring
  constructor
  · intro h
    have hdiff : ∀ i j, (n : ℤ) ∣ y i - y j := by
      intro i j
      have hij := dvd_sub (h j) (h i)
      rwa [sub_sub_sub_cancel_left] at hij
    refine ⟨hdiff, fun j => ?_⟩
    rw [← dvd_mul_iff_ediv_gcd_dvd hn0]
    have h1 : (n : ℤ) ∣ (2 * c + 1) * ∑ i, (y i - y j) :=
      dvd_mul_of_dvd_right (Finset.dvd_sum fun i _ => hdiff i j) _
    have hj := h j
    rw [key j] at hj
    exact (dvd_add_right h1).1 hj
  · rintro ⟨hdiff, hdiv⟩ j
    rw [key j]
    exact dvd_add (dvd_mul_of_dvd_right (Finset.dvd_sum fun i _ => hdiff i j) _)
      ((dvd_mul_iff_ediv_gcd_dvd hn0 _).2 (hdiv j))

end Langlands.Covering.Dual
