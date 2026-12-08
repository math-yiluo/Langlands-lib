import Langlands.Global.RankinSelberg.RealCompactDiracCorner
import Langlands.Representation.Archimedean.ComplexStandardNontrivialProof
import Mathlib.Analysis.CStarAlgebra.Matrix

/-! # Corner minor estimates on the unitary group -/

noncomputable section

open Finset Matrix
open scoped ComplexConjugate

set_option autoImplicit false

namespace Langlands.Global.RankinSelbergGlobal.ComplexCompactDirac

open Langlands.Archimedean Langlands.Archimedean.MatrixMinor
open LowerUnipotentRestriction
open RealCompactDirac (tail mem_tail tail_zero tail_of_le tail_eq_insert notMem_tail_succ
  tail_map_succ lowerConstant)

variable {n : ℕ}
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ

/-- The lower-right corner determinant on rows and columns with index at least `l`. -/
def corner (X : Mat) (l : ℕ) : ℂ := minor X (tail n l) (tail n l)

theorem corner_zero (X : Mat) : corner X 0 = X.det := by
  rw [corner, tail_zero, minor_univ]

theorem corner_of_le (X : Mat) {l : ℕ} (hl : n ≤ l) : corner X l = 1 := by
  rw [corner, tail_of_le hl, minor_empty]

theorem corner_eq_lowMinor (X : Mat) (l : ℕ) : corner X l = lowMinor l X := by
  let e : Fin (tail n l).card ≃ LowIdx n l :=
    (Finset.orderIsoOfFin (tail n l) rfl).toEquiv.trans
      (Equiv.subtypeEquivRight fun _ => mem_tail)
  rw [corner, minor_eq rfl rfl, lowMinor]
  exact Matrix.det_submatrix_equiv_self e (X.submatrix Subtype.val Subtype.val)

theorem corner_one (l : ℕ) : corner (1 : Mat) l = 1 := by
  simp [corner, minor_one]

theorem continuous_corner (l : ℕ) : Continuous (fun X : Mat => corner X l) :=
  continuous_minor _ _

theorem corner_upper_mul {b : Mat} (hb : b.IsUpperTriangular) (X : Mat) (l : ℕ) :
    corner (b * X) l = (∏ i ∈ tail n l, b i i) * corner X l := by
  rw [corner_eq_lowMinor, lowMinor_mul_of_isUpperTriangular l hb, ← corner_eq_lowMinor,
    Finset.prod_subtype (tail n l) (fun _ => mem_tail)]

theorem corner_of_isLowerUnipotent {L : Mat} (hL : IsLowerUnipotent L) (l : ℕ) :
    corner L l = 1 := by
  rw [corner, minor_of_isLowerTriangular (fun i j hij => hL.1 i j hij)]
  exact Finset.prod_eq_one fun i _ => hL.2 i

theorem corner_eq_prod {X b L : Mat} (hb : b.IsUpperTriangular)
    (hL : IsLowerUnipotent L) (hX : X = b * L) (l : ℕ) :
    corner X l = ∏ i ∈ tail n l, b i i := by
  rw [hX, corner_upper_mul hb, corner_of_isLowerUnipotent hL, mul_one]

theorem corner_eq_mul_succ {X b L : Mat} (hb : b.IsUpperTriangular)
    (hL : IsLowerUnipotent L) (hX : X = b * L) (l : Fin n) :
    corner X l = b l l * corner X ((l : ℕ) + 1) := by
  rw [corner_eq_prod hb hL hX, corner_eq_prod hb hL hX, tail_eq_insert l.2,
    Finset.prod_insert (notMem_tail_succ l.2)]

private theorem corner_submatrix_succ {m : ℕ} (X : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)
    (l : ℕ) : corner (X.submatrix Fin.succ Fin.succ) l = corner X (l + 1) := by
  have h := minor_submatrix_orderEmb (Fin.succOrderEmb m) X (tail m l) (tail m l)
  rw [Fin.coe_succOrderEmb, tail_map_succ] at h
  exact h

/-- Nonvanishing of the corner minors gives the hypothesis of upper–lower decomposition. -/
theorem cornerNonzero_of_corner_ne_zero : ∀ {m : ℕ} {X : Matrix (Fin m) (Fin m) ℂ},
    (∀ l < m, corner X l ≠ 0) → CornerNonzero m X
  | 0, _, _ => trivial
  | m + 1, X, h => by
    refine ⟨?_, cornerNonzero_of_corner_ne_zero fun l hl => ?_⟩
    · rw [← corner_zero]
      exact h 0 (Nat.succ_pos m)
    · rw [corner_submatrix_succ]
      exact h (l + 1) (Nat.succ_lt_succ hl)

private theorem sum_norm_minor_sq (k : Matrix.unitaryGroup (Fin n) ℂ) (A : Finset (Fin n)) :
    ∑ C ∈ powersetCard A.card (univ : Finset (Fin n)), ‖minor k.val A C‖ ^ 2 = 1 := by
  have h := minor_mul k.val k.valᴴ (A := A) (B := A) rfl rfl
  have hk : k.val * k.valᴴ = 1 := Unitary.mul_star_self_of_mem k.prop
  rw [hk, minor_one, ite_eq_left rfl] at h
  apply Complex.ofReal_injective
  rw [Complex.ofReal_one, h, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun C _ => ?_
  have hconj : k.valᴴ = (k.val.map (starRingEnd ℂ)).transpose := rfl
  rw [hconj, minor_transpose, minor_map, Complex.ofReal_pow]
  exact (Complex.mul_conj' _).symm

theorem norm_corner_le_one (k : Matrix.unitaryGroup (Fin n) ℂ) (l : ℕ) :
    ‖corner k.val l‖ ≤ 1 := by
  have hA : tail n l ∈ powersetCard (tail n l).card (univ : Finset (Fin n)) :=
    mem_powersetCard.mpr ⟨subset_univ _, rfl⟩
  have hs : ‖corner k.val l‖ ^ 2 ≤ 1 := by
    rw [← sum_norm_minor_sq k (tail n l)]
    exact Finset.single_le_sum (f := fun C => ‖minor k.val (tail n l) C‖ ^ 2)
      (fun C _ => sq_nonneg _) hA
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) zero_le_one two_ne_zero).1 (by simpa using hs)

private def addColumn (j i : Fin n) : Mat := 1 + Matrix.single j i 1

private theorem mul_addColumn_apply (Y : Mat) (j i r c : Fin n) :
    (Y * addColumn j i) r c = Y r c + if c = i then Y r j else 0 := by
  rw [addColumn, Matrix.mul_add, Matrix.mul_one, Matrix.add_apply]
  congr 1
  by_cases hc : c = i
  · subst hc
    rw [Matrix.mul_single_apply_same, mul_one, ite_eq_left rfl]
  · rw [ite_eq_right hc, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [Matrix.single_apply, ite_eq_right (fun h => hc h.2.symm), mul_zero]

private theorem corner_lower_mul_addColumn {L : Mat} (hL : IsLowerUnipotent L)
    {i j : Fin n} : corner (L * addColumn j i) i = 1 + L i j := by
  let Z : Mat := fun r c =>
    if i ≤ r then (L * addColumn j i) r c else (1 : Mat) r c
  have hZ : Z.IsLowerTriangular := by
    intro r c hrc
    change r < c at hrc
    change (if i ≤ r then (L * addColumn j i) r c else (1 : Mat) r c) = 0
    split_ifs with hr
    · rw [mul_addColumn_apply, hL.1 r c hrc, zero_add,
        ite_eq_right (ne_of_gt (hr.trans_lt hrc))]
    · exact Matrix.one_apply_ne (ne_of_lt hrc)
  have hcongr : corner (L * addColumn j i) i = minor Z (tail n i) (tail n i) :=
    minor_congr fun r hr c _ => by
      simp only [Z, ite_eq_left (Fin.le_def.mpr (mem_tail.1 hr))]
  rw [hcongr, minor_of_isLowerTriangular hZ, tail_eq_insert i.2,
    Finset.prod_insert (notMem_tail_succ i.2)]
  have hrest : ∏ l ∈ tail n ((i : ℕ) + 1), Z l l = 1 := by
    refine Finset.prod_eq_one fun l hl => ?_
    have hil : i < l := Fin.lt_def.mpr (mem_tail.1 hl)
    simp [Z, hil.le, mul_addColumn_apply, hL.2 l, hil.ne']
  rw [hrest, mul_one]
  simp [Z, mul_addColumn_apply, hL.2 i]

private theorem norm_minor_le_of_entry_le_two {Y : Mat} (hY : ∀ r c, ‖Y r c‖ ≤ 2)
    (A : Finset (Fin n)) : ‖minor Y A A‖ ≤ (n.factorial : ℝ) * 2 ^ n := by
  rw [minor_eq rfl rfl]
  have h := Matrix.det_le (A := Y.submatrix (A.orderEmbOfFin rfl) (A.orderEmbOfFin rfl))
    (abv := NormedField.toAbsoluteValue ℂ) (x := (2 : ℝ)) fun r c => hY _ _
  simp only [NormedField.toAbsoluteValue_apply, Fintype.card_fin, nsmul_eq_mul] at h
  have hcard : A.card ≤ n := by simpa using Finset.card_le_univ A
  refine h.trans (mul_le_mul ?_ ?_ (by positivity) (by positivity))
  · exact_mod_cast Nat.factorial_le hcard
  · exact pow_le_pow_right₀ (by norm_num) hcard

/-- Multiplying a lower unipotent entry by its corner norm bounds it uniformly on the unitary
big cell. -/
theorem norm_lower_entry_mul_corner_le (k : Matrix.unitaryGroup (Fin n) ℂ) {b L : Mat}
    (hb : b.IsUpperTriangular) (hL : IsLowerUnipotent L) (he : k.val = b * L)
    (i j : Fin n) : ‖L i j‖ * ‖corner k.val i‖ ≤ lowerConstant n := by
  have h1 : corner (k.val * addColumn j i) i = corner k.val i * (1 + L i j) := by
    rw [he, Matrix.mul_assoc, corner_upper_mul hb, corner_lower_mul_addColumn hL,
      corner_eq_prod hb hL rfl]
  have hent (r c : Fin n) : ‖(k.val * addColumn j i) r c‖ ≤ 2 := by
    rw [mul_addColumn_apply]
    split_ifs
    · exact (norm_add_le _ _).trans (by
        linarith [entry_norm_bound_of_unitary k.prop r c, entry_norm_bound_of_unitary k.prop r j])
    · rw [add_zero]
      exact (entry_norm_bound_of_unitary k.prop r c).trans (by norm_num)
  have h2 : ‖corner k.val i‖ * ‖1 + L i j‖ ≤ (n.factorial : ℝ) * 2 ^ n := by
    rw [← norm_mul, ← h1]
    exact norm_minor_le_of_entry_le_two hent _
  have h3 : ‖L i j‖ ≤ ‖1 + L i j‖ + 1 := by
    have h := norm_sub_le (1 + L i j) (1 : ℂ)
    rwa [add_sub_cancel_left, norm_one] at h
  calc
    ‖L i j‖ * ‖corner k.val i‖ ≤ (‖1 + L i j‖ + 1) * ‖corner k.val i‖ := by gcongr
    _ = ‖corner k.val i‖ * ‖1 + L i j‖ + ‖corner k.val i‖ := by ring
    _ ≤ lowerConstant n := by
      unfold lowerConstant
      linarith [norm_corner_le_one k i]

end Langlands.Global.RankinSelbergGlobal.ComplexCompactDirac
