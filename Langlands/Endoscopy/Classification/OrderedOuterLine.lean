import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp

/-! # The outer line Levi of the split four-dimensional orthogonal group -/

noncomputable section
namespace Langlands.Endoscopy.Classification.OuterLine
open Matrix Filter Topology
universe u

abbrev Mat (F : Type u) := Matrix (Fin 4) (Fin 4) F

def form (F : Type u) [Field F] : Mat F :=
  !![0,0,0,1; 0,0,1,0; 0,1,0,0; 1,0,0,0]

section
variable {F : Type u} [Field F]

def point (a u : Fˣ) : Mat F :=
  !![(a : F),0,0,0; 0,0,(u : F),0; 0,((u⁻¹ : Fˣ) : F),0,0; 0,0,0,((a⁻¹ : Fˣ) : F)]

def Blocks (g : Mat F) : Prop :=
  g 0 1 = 0 ∧ g 0 2 = 0 ∧ g 0 3 = 0 ∧ g 1 0 = 0 ∧ g 1 3 = 0 ∧
  g 2 0 = 0 ∧ g 2 3 = 0 ∧ g 3 0 = 0 ∧ g 3 1 = 0 ∧ g 3 2 = 0

theorem point_form (a u : Fˣ) : (point a u)ᵀ * form F * point a u = form F := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [point, form, mul_apply, Fin.sum_univ_four]

theorem point_det (a u : Fˣ) : (point a u).det = -1 := by
  rw [det_succ_row_zero, Fin.sum_univ_four]
  simp [point, det_fin_three, Fin.succAbove]

private theorem point_square (a u : Fˣ) :
    point a u * point a u = diagonal ![(a : F)^2,1,1,((a⁻¹ : Fˣ) : F)^2] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [point, mul_apply, Fin.sum_univ_four, diagonal, pow_two]

private theorem zero_of_mul {a b x : F} (h : a * x = x * b) (hne : a ≠ b) : x = 0 := by
  rw [mul_comm x] at h
  exact (mul_eq_zero.mp (show (a - b) * x = 0 by rw [sub_mul, h, sub_self])).resolve_left
    (sub_ne_zero.mpr hne)

private theorem inv_sq_ne {a : Fˣ} (ha : (a : F) ^ 2 ≠ 1) : ((a⁻¹ : Fˣ) : F)^2 ≠ 1 := by
  simpa [inv_pow] using ha

/-- Separation between the line and the hyperbolic plane uses squares.
Separation of the two lines uses the original intertwining equation. -/
theorem blocks_of_intertwines {a b u v : Fˣ} {g : Mat F}
    (ha : (a : F)^2 ≠ 1) (hb : (b : F)^2 ≠ 1) (hab : a ≠ b⁻¹)
    (h : point a u * g = g * point b v) : Blocks g := by
  have hh : (point a u * point a u) * g = g * (point b v * point b v) := by
    rw [Matrix.mul_assoc, h, ← Matrix.mul_assoc, h, Matrix.mul_assoc]
  rw [point_square, point_square] at hh
  have off (i j : Fin 4) := congrFun (congrFun hh i) j
  simp only [diagonal_mul, mul_diagonal] at off
  have h03 := congrFun (congrFun h 0) 3
  have h30 := congrFun (congrFun h 3) 0
  simp [point, mul_apply, Fin.sum_univ_four] at h03 h30
  have hne : (a : F) ≠ ((b⁻¹ : Fˣ) : F) := fun e => hab (Units.ext e)
  have hne' : ((a⁻¹ : Fˣ) : F) ≠ (b : F) := fun e => hab (inv_eq_iff_eq_inv.mp (Units.ext e))
  simp only [Units.val_inv_eq_inv_val] at hne hne'
  exact ⟨zero_of_mul (off 0 1) ha, zero_of_mul (off 0 2) ha, zero_of_mul h03 hne,
    zero_of_mul (off 1 0) hb.symm, zero_of_mul (off 1 3) (inv_sq_ne hb).symm,
    zero_of_mul (off 2 0) hb.symm, zero_of_mul (off 2 3) (inv_sq_ne hb).symm,
    zero_of_mul h30 hne', zero_of_mul (off 3 1) (inv_sq_ne ha), zero_of_mul (off 3 2) (inv_sq_ne ha)⟩

theorem centralizer {a u : Fˣ} {g : Mat F} (ha : (a : F)^2 ≠ 1)
    (h : point a u * g = g * point a u) : Blocks g := by
  refine blocks_of_intertwines ha ha (fun e => ha ?_) h
  rw [pow_two]
  exact (congrArg (fun x : Fˣ => (x : F) * (a : F)) e).trans a.inv_val

/-- The two split tori, acting respectively on the lines and the plane. -/
def torus (z r : Fˣ) : Mat F :=
  diagonal ![(z : F), (r : F), ((r⁻¹ : Fˣ) : F), ((z⁻¹ : Fˣ) : F)]

theorem torus_form (z r : Fˣ) : (torus z r)ᵀ * form F * torus z r = form F := by
  ext i j
  simp only [torus, diagonal_transpose, mul_diagonal, diagonal_mul]
  fin_cases i <;> fin_cases j <;> simp [form]

theorem torus_det (z r : Fˣ) : (torus z r).det = 1 := by
  simp [torus, det_diagonal, Fin.prod_univ_four]

theorem torus_intertwines (a v r : Fˣ) :
    point a (r^2 * v) * torus 1 r = torus 1 r * point a v := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [point, torus, pow_two] <;> field_simp

theorem torus_translate (z a u : Fˣ) : torus z 1 * point a u = point (z * a) u := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [point, torus, mul_comm]

theorem torus_central (z : Fˣ) {g : Mat F} (hg : Blocks g) :
    torus z 1 * g = g * torus z 1 := by
  obtain ⟨a,b,c,d,e,f,h,i,j,k⟩ := hg
  ext s t
  fin_cases s <;> fin_cases t <;> simp [torus, a,b,c,d,e,f,h,i,j,k, mul_comm]

theorem torus_mul (z w : Fˣ) : torus z 1 * torus w 1 = torus (z * w) 1 := by
  rw [torus, torus, diagonal_mul_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [torus, diagonal, mul_comm]

theorem torus_pow (z : Fˣ) (n : ℕ) : torus z 1 ^ n = torus (z^n) 1 := by
  induction n with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp [torus, diagonal, one_apply]
  | succ n ih => rw [pow_succ, ih, torus_mul, pow_succ]

theorem levi_class [CharZero F] {a b u v : Fˣ} {g : Mat F}
    (hg : Blocks g) (ho : gᵀ * form F * g = form F)
    (h : point a u * g = g * point b v) :
    a = b ∧ ∃ r : Fˣ, u = r^2 * v := by
  obtain ⟨h01,h02,h03,h10,h13,h20,h23,h30,h31,h32⟩ := hg
  have eq03 := congrFun (congrFun ho 0) 3
  have eq11 := congrFun (congrFun ho 1) 1
  have eq12 := congrFun (congrFun ho 1) 2
  simp [form, mul_apply, Fin.sum_univ_four, h01,h02,h03,h10,h13,h20,h23,h30,h31,h32]
    at eq03 eq11 eq12
  have h00 := congrFun (congrFun h 0) 0
  have h11 := congrFun (congrFun h 1) 1
  have h12 := congrFun (congrFun h 1) 2
  simp [point, mul_apply, Fin.sum_univ_four] at h00 h11 h12
  constructor
  · apply Units.ext
    by_contra hn
    simp [zero_of_mul h00 hn] at eq03
  have hz : g 1 1 * g 2 1 = 0 := by
    apply (mul_eq_zero.mp (show (2 : F) * (g 1 1 * g 2 1) = 0 by
      rw [two_mul, ← eq11, mul_comm (g 2 1) (g 1 1)])).resolve_left
    exact two_ne_zero
  rcases mul_eq_zero.mp hz with he | he
  · simp [he] at eq12
    have hn : g 1 2 ≠ 0 := by intro e; simp [e] at eq12
    refine ⟨Units.mk0 (g 1 2) hn / v, Units.ext ?_⟩
    have heq := congrArg (fun x => x * g 1 2) h11
    simp only [mul_assoc (u : F), eq12, mul_one] at heq
    simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_div_eq_div_val, Units.val_mk0]
    rw [heq]
    field_simp
  · simp [he] at eq12
    have hn : g 1 1 ≠ 0 := by intro e; simp [e] at eq12
    refine ⟨Units.mk0 (g 1 1) hn, Units.ext ?_⟩
    have heq := congrArg (fun x => x * g 1 1) h12
    simp only [mul_assoc, mul_comm (g 2 2) (g 1 1), eq12, mul_one] at heq
    simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_mk0]
    rw [heq, pow_two, mul_assoc, mul_comm (v : F)]

theorem translated_intertwines {z a b u v : Fˣ} {g : Mat F}
    (hg : Blocks g) (h : point a u * g = g * point b v) :
    point (z * a) u * g = g * point (z * b) v := by
  rw [← torus_translate, ← torus_translate, Matrix.mul_assoc, h,
    ← Matrix.mul_assoc, torus_central z hg, Matrix.mul_assoc]

theorem transporters {z a b u v : Fˣ}
    (ha : ((z * a : Fˣ) : F)^2 ≠ 1) (hb : ((z * b : Fˣ) : F)^2 ≠ 1)
    (hab : z * a ≠ (z * b)⁻¹) (g : Mat F) :
    point (z * a) u * g = g * point (z * b) v ↔
      Blocks g ∧ point a u * g = g * point b v := by
  constructor
  · intro h
    have hg := blocks_of_intertwines ha hb hab h
    exact ⟨hg, by simpa using translated_intertwines (z := z⁻¹) hg h⟩
  · exact fun ⟨hg,h⟩ => translated_intertwines hg h

theorem class_iff [CharZero F] {z a b : Fˣ}
    (ha : ((z * a : Fˣ) : F)^2 ≠ 1) (hb : ((z * b : Fˣ) : F)^2 ≠ 1)
    (hab : z * a ≠ (z * b)⁻¹) (u v : Fˣ) :
    (∃ g : Mat F, gᵀ * form F * g = form F ∧ g.det = 1 ∧
      point (z * a) u * g = g * point (z * b) v) ↔
      a = b ∧ ∃ r : Fˣ, u = r^2 * v := by
  constructor
  · rintro ⟨g,ho,_,h⟩
    obtain ⟨hg, h'⟩ := (transporters ha hb hab g).mp h
    exact levi_class hg ho h'
  · rintro ⟨rfl,r,rfl⟩
    exact ⟨torus 1 r, torus_form 1 r, torus_det 1 r, torus_intertwines _ _ _⟩

end

section
variable {F : Type u} [NormedField F]

private theorem separated {a b : Fˣ} (ha : ‖(a : F)‖ < 1) (hb : ‖(b : F)‖ < 1) :
    a ≠ b⁻¹ := by
  intro e
  have h : ‖(a : F) * (b : F)‖ < 1 := by
    rw [norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) hb.le) ha
  rw [← Units.val_mul, e, inv_mul_cancel, Units.val_one, norm_one] at h
  exact lt_irrefl _ h

private theorem regular {a : Fˣ} (ha : ‖(a : F)‖ < 1) : (a : F)^2 ≠ 1 := by
  intro e
  apply separated ha ha
  exact eq_inv_iff_mul_eq_one.mpr (Units.ext (by simpa [pow_two] using e))

theorem deep (z : Fˣ) (hz : ‖(z : F)‖ < 1) (B : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ a : Fˣ, ‖(a : F)‖ ≤ B → ‖((z^n * a : Fˣ) : F)‖ < 1 := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hz).mul_const B
  rw [zero_mul] at h
  filter_upwards [h.eventually (gt_mem_nhds zero_lt_one)] with n hn a ha
  rw [Units.val_mul, Units.val_pow_eq_pow_val, norm_mul, norm_pow]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left ha (pow_nonneg (norm_nonneg _) n)) hn

/-- Uniform in the initial line parameters of bounded norm, the plane
parameters and the ambient transporter, including the centralizer case. -/
theorem deep_transporters (z : Fˣ) (hz : ‖(z : F)‖ < 1) (B : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ a b : Fˣ, ‖(a : F)‖ ≤ B → ‖(b : F)‖ ≤ B →
      ∀ (u v : Fˣ) (g : Mat F),
        (torus z 1 ^ n * point a u) * g = g * (torus z 1 ^ n * point b v) ↔
          Blocks g ∧ point a u * g = g * point b v := by
  filter_upwards [deep z hz B] with n hn a b ha hb u v g
  rw [torus_pow, torus_translate, torus_translate]
  exact transporters (regular (hn a ha)) (regular (hn b hb)) (separated (hn a ha) (hn b hb)) g

theorem deep_class_iff [CharZero F] (z : Fˣ) (hz : ‖(z : F)‖ < 1) (B : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ a b : Fˣ, ‖(a : F)‖ ≤ B → ‖(b : F)‖ ≤ B →
      ∀ u v : Fˣ, (∃ g : Mat F, gᵀ * form F * g = form F ∧ g.det = 1 ∧
        (torus z 1 ^ n * point a u) * g = g * (torus z 1 ^ n * point b v)) ↔
        a = b ∧ ∃ r : Fˣ, u = r^2 * v := by
  filter_upwards [deep z hz B] with n hn a b ha hb u v
  rw [torus_pow, torus_translate, torus_translate]
  exact class_iff (regular (hn a ha)) (regular (hn b hb)) (separated (hn a ha) (hn b hb)) u v

end
end Langlands.Endoscopy.Classification.OuterLine
