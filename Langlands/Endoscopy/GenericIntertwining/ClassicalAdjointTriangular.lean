import Langlands.Endoscopy.GenericIntertwining.ClassicalAdjointColumn
import Langlands.Endoscopy.GenericIntertwining.ClassicalAdjointAssembly

/-! # Triangularization of block diagonal elements of classical dual groups -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open ClassicalTits ClassicalWeight ClassicalPinned MatrixWeight PinnedRoot OppositeRoot
open scoped Matrix

namespace ClassicalAdjoint

namespace AntiForm

section Common

variable {T : Type} [AddCommGroup T]

theorem det_inv_mul_det {d : ℕ} (g : GL (Fin d) ℂ) : (g⁻¹).val.det * g.val.det = 1 := by
  rw [← Matrix.det_mul, Units.inv_mul, Matrix.det_one]

theorem det_conj {d : ℕ} (g : GL (Fin d) ℂ) (x : Mat d) :
    ((g⁻¹).val * x * g.val).det = x.det := by
  rw [Matrix.det_mul, Matrix.det_mul, mul_comm ((g⁻¹).val.det), mul_assoc, det_inv_mul_det,
    mul_one]

theorem blocks_one {d : ℕ} (c : Fin d → T) : Blocks c false (1 : GL (Fin d) ℂ).val := by
  intro i j h
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [Units.val_one, Matrix.one_apply] at h
  split_ifs at h with e
  · rw [e]
  · exact absurd rfl h

/-- An eigenvalue of an invertible matrix is nonzero. -/
theorem eigen_ne_zero {d : ℕ} {x : Mat d} (hx : x.det ≠ 0) {f : Fin d → ℂ} (hf : f ≠ 0)
    {μ : ℂ} (hμ : x *ᵥ f = μ • f) : μ ≠ 0 := by
  rintro rfl
  rw [zero_smul] at hμ
  exact hx (Matrix.exists_mulVec_eq_zero_iff.mp ⟨f, hf, hμ⟩)

/-- Conjugating by a matrix whose first column is an eigenvector makes the first column a
multiple of the first basis vector. -/
theorem conj_col_zero {d : ℕ} {x : Mat (d + 1)} {g : GL (Fin (d + 1)) ℂ}
    {f : Fin (d + 1) → ℂ} {μ : ℂ} (hgf : g.val *ᵥ Pi.single 0 1 = f) (hμ : x *ᵥ f = μ • f)
    (i : Fin (d + 1)) : ((g⁻¹).val * x * g.val) i 0 = if i = 0 then μ else 0 := by
  have hgi : (g⁻¹).val *ᵥ f = Pi.single 0 1 := by
    rw [← hgf, Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      Matrix.one_mulVec]
  have hcol : ((g⁻¹).val * x * g.val) *ᵥ Pi.single 0 1 = μ • Pi.single 0 1 := by
    rw [← Matrix.mulVec_mulVec, hgf, ← Matrix.mulVec_mulVec, hμ, Matrix.mulVec_smul, hgi]
  have h := congrFun hcol i
  simp only [mulVec_single_col] at h
  rw [h]
  by_cases hi : i = 0 <;> simp [hi]

omit [AddCommGroup T] in
theorem classSpace_ne_bot {d : ℕ} (c : Fin d → T) (a : Fin d) : classSpace c (c a) ≠ ⊥ := by
  intro h
  have he := single_mem_classSpace c a
  rw [h, Submodule.mem_bot] at he
  have h1 := congrFun he a
  simp at h1

end Common

section Form

variable {T : Type} [AddCommGroup T] [DecidableEq T]

omit [DecidableEq T] in
theorem blocks_submatrix_inner {d : ℕ} {c : Fin (d + 2) → T} {y : Mat (d + 2)}
    (hb : Blocks c false y) : Blocks (c ∘ inner) false (y.submatrix inner inner) := by
  intro a b h
  have e := hb (inner a) (inner b) h
  simp only [Bool.false_eq_true, ↓reduceIte] at e ⊢
  exact e

/-- A block diagonal isometry of determinant one of an antidiagonal form is conjugate to an
upper triangular matrix by a block diagonal isometry of determinant one. -/
theorem exists_upper (hT : ∀ γ : T, γ + γ = 0 → γ = 0) :
    ∀ (d : ℕ) (S : Signs d) (c : Fin d → T), (∀ a, c a.rev = -c a) →
      ∀ x : Mat d, Iso S x → x.det = 1 → Blocks c false x →
      ∃ h : GL (Fin d) ℂ, Iso S h.val ∧ h.val.det = 1 ∧ Blocks c false h.val ∧
        ((h⁻¹).val * x * h.val).IsUpperTriangular := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d IH =>
  intro S c hc x hx hdet hb
  have trivial1 : Iso S (1 : GL (Fin d) ℂ).val := by
    unfold Iso
    rw [Units.val_one, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
  rcases d with _ | _ | d
  · refine ⟨1, trivial1, by simp, blocks_one c, ?_⟩
    intro i
    exact i.elim0
  · refine ⟨1, trivial1, by simp, blocks_one c, ?_⟩
    intro i j hij
    exfalso
    have := i.isLt
    have := j.isLt
    rw [Fin.lt_def] at hij
    omega
  · obtain ⟨f, hf, hfW, hff, ⟨μ, hμ⟩, hcase⟩ := exists_isotropic_eigen S hc hT hx hdet hb
    obtain ⟨g, hg, hgd, hgb, hgf⟩ := exists_conj_of_isotropic S hc hT hf hfW hff hcase
    have hμ0 : μ ≠ 0 := eigen_ne_zero (by rw [hdet]; exact one_ne_zero) hf hμ
    set y := (g⁻¹).val * x * g.val with hy
    have hyi : Iso S y := iso_mul (iso_mul (iso_inv hg) hx) hg
    have hyd : y.det = 1 := by rw [hy, det_conj, hdet]
    have hyb : Blocks c false y := blocks_mul c (blocks_mul c (blocks_inv c hgb) hb) hgb
    have h0 : ∀ i, y i 0 = if i = 0 then μ else 0 := conj_col_zero hgf hμ
    have hl := last_row hyi hμ0 h0
    set y' := y.submatrix inner inner with hy'
    have hy'i : Iso S.inner y' := iso_submatrix_inner hyi hl
    have hy'd : y'.det = 1 := by rw [hy', det_submatrix_inner hμ0 h0 hl, hyd]
    have hy'b : Blocks (c ∘ inner) false y' := blocks_submatrix_inner hyb
    have hc' : ∀ a, (c ∘ inner) a.rev = -(c ∘ inner) a := by
      intro a
      simp only [Function.comp]
      rw [← inner_rev, hc]
    obtain ⟨h', hh'i, hh'd, hh'b, hh'u⟩ :=
      IH d (by omega) S.inner (c ∘ inner) hc' y' hy'i hy'd hy'b
    refine ⟨g * embedGL h', ?_, ?_, ?_, ?_⟩
    · rw [Units.val_mul, embedGL_val]
      exact iso_mul hg (iso_embed hh'i)
    · rw [Units.val_mul, embedGL_val, Matrix.det_mul, det_embed, hgd, hh'd, one_mul]
    · rw [Units.val_mul, embedGL_val]
      exact blocks_mul c hgb (blocks_embed hh'b)
    · have e : ((g * embedGL h')⁻¹).val * x * (g * embedGL h').val =
          embed (h'⁻¹).val * y * embed h'.val := by
        rw [mul_inv_rev, Units.val_mul, Units.val_mul, embedGL_inv_val, embedGL_val, hy]
        simp only [Matrix.mul_assoc]
      rw [e]
      exact upper_embed_conj h0 hl hh'u

end Form

section Linear

variable {T : Type} [AddCommGroup T] [DecidableEq T]

/-- The identity matrix with its first column replaced by `f`. -/
def colOf {d : ℕ} (f : Fin (d + 1) → ℂ) : Mat (d + 1) :=
  Matrix.of fun i j => if j = 0 then f i else if i = j then 1 else 0

omit [AddCommGroup T] [DecidableEq T] in
theorem det_colOf {d : ℕ} (f : Fin (d + 1) → ℂ) : (colOf f).det = f 0 := by
  rw [Matrix.det_of_isLowerTriangular _ ?_, Fin.prod_univ_succ]
  · simp [colOf, Fin.succ_ne_zero]
  · intro i j hij
    have hij' : i < j := OrderDual.toDual_lt_toDual.mp hij
    have hj : j ≠ 0 := fun h => by rw [h] at hij'; exact Fin.not_lt_zero _ hij'
    simp [colOf, hj, ne_of_lt hij']

omit [AddCommGroup T] [DecidableEq T] in
theorem colOf_col_zero {d : ℕ} (f : Fin (d + 1) → ℂ) : colOf f *ᵥ Pi.single 0 1 = f := by
  rw [mulVec_single_col]
  funext i
  simp [colOf]

omit [DecidableEq T] in
theorem blocks_colOf {d : ℕ} {c : Fin (d + 1) → T} {f : Fin (d + 1) → ℂ}
    (hfW : f ∈ classSpace c (c 0)) : Blocks c false (colOf f) := by
  intro i j h
  simp only [Bool.false_eq_true, ↓reduceIte]
  simp only [colOf, Matrix.of_apply] at h
  split_ifs at h with h1 h2
  · rw [h1]; exact hfW i h
  · rw [h2]
  · exact absurd rfl h

/-- A nonzero vector of class `c 0` is the first column of an invertible block diagonal
matrix. -/
theorem exists_conj_linear {d : ℕ} {c : Fin (d + 1) → T} {f : Fin (d + 1) → ℂ} (hf : f ≠ 0)
    (hfW : f ∈ classSpace c (c 0)) :
    ∃ g : GL (Fin (d + 1)) ℂ, Blocks c false g.val ∧ g.val *ᵥ Pi.single 0 1 = f := by
  obtain ⟨p, hp⟩ := Function.ne_iff.mp hf
  have hcp : c p = c 0 := hfW p hp
  let π : Equiv.Perm (Fin (d + 1)) := Equiv.swap 0 p
  have hdetP : (sperm π fun _ => 1).det ≠ 0 := by
    rw [det_sperm, Finset.prod_const_one, mul_one]
    exact Int.cast_ne_zero.mpr (Units.ne_zero _)
  let R : GL (Fin (d + 1)) ℂ := Matrix.GeneralLinearGroup.mkOfDetNeZero _ hdetP
  have hRb : Blocks c false R.val := blocks_sperm _ (class_swap hcp.symm)
  set f' := R.val *ᵥ f with hf'
  have hf'0 : f' 0 ≠ 0 := by
    show (sperm π (fun _ => 1) *ᵥ f) 0 ≠ 0
    rw [sperm_mulVec]
    simp only [π, Equiv.symm_swap, Equiv.swap_apply_left, one_mul]
    exact hp
  have hf'W : f' ∈ classSpace c (c 0) := mulVec_mem_classSpace hRb hfW
  let G' : GL (Fin (d + 1)) ℂ :=
    Matrix.GeneralLinearGroup.mkOfDetNeZero (colOf f') (by rw [det_colOf]; exact hf'0)
  refine ⟨R⁻¹ * G', ?_, ?_⟩
  · rw [Units.val_mul]
    exact blocks_mul c (blocks_inv c hRb) (blocks_colOf hf'W)
  · rw [Units.val_mul, ← Matrix.mulVec_mulVec]
    show (R⁻¹).val *ᵥ (colOf f' *ᵥ Pi.single 0 1) = f
    rw [colOf_col_zero, hf', Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel,
      Units.val_one, Matrix.one_mulVec]

/-- The matrix acting by `A` on the coordinates `j.succ` and fixing the first basis
vector. -/
def embed1 {d : ℕ} (A : Mat d) : Mat (d + 1) := Matrix.of fun i j =>
  Fin.cases (Fin.cases 1 (fun _ => 0) j) (fun i' => Fin.cases 0 (fun j' => A i' j') j) i

omit [AddCommGroup T] [DecidableEq T] in
@[simp] theorem embed1_zero_zero {d : ℕ} (A : Mat d) : embed1 A 0 0 = 1 := by simp [embed1]

omit [AddCommGroup T] [DecidableEq T] in
@[simp] theorem embed1_zero_succ {d : ℕ} (A : Mat d) (j : Fin d) : embed1 A 0 j.succ = 0 := by
  simp [embed1]

omit [AddCommGroup T] [DecidableEq T] in
@[simp] theorem embed1_succ_zero {d : ℕ} (A : Mat d) (i : Fin d) : embed1 A i.succ 0 = 0 := by
  simp [embed1]

omit [AddCommGroup T] [DecidableEq T] in
@[simp] theorem embed1_succ_succ {d : ℕ} (A : Mat d) (i j : Fin d) :
    embed1 A i.succ j.succ = A i j := by
  simp [embed1]

omit [AddCommGroup T] [DecidableEq T] in
theorem embed1_mul {d : ℕ} (A B : Mat d) : embed1 (A * B) = embed1 A * embed1 B := by
  ext i j
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩ <;>
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j, rfl⟩ <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ]

omit [AddCommGroup T] [DecidableEq T] in
theorem embed1_one {d : ℕ} : embed1 (1 : Mat d) = 1 := by
  ext i j
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩ <;>
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j, rfl⟩ <;>
    simp [Matrix.one_apply, Fin.succ_ne_zero, fun (j : Fin d) => (Fin.succ_ne_zero j).symm]

/-- `embed1` on invertible matrices. -/
def embed1GL {d : ℕ} (h : GL (Fin d) ℂ) : GL (Fin (d + 1)) ℂ where
  val := embed1 h.val
  inv := embed1 (h⁻¹).val
  val_inv := by rw [← embed1_mul, Units.mul_inv, embed1_one]
  inv_val := by rw [← embed1_mul, Units.inv_mul, embed1_one]

omit [AddCommGroup T] [DecidableEq T] in
theorem embed1GL_val {d : ℕ} (h : GL (Fin d) ℂ) : (embed1GL h).val = embed1 h.val := rfl

omit [AddCommGroup T] [DecidableEq T] in
theorem embed1GL_inv_val {d : ℕ} (h : GL (Fin d) ℂ) :
    (embed1GL h)⁻¹.val = embed1 (h⁻¹).val := rfl

omit [DecidableEq T] in
theorem blocks_embed1 {d : ℕ} {c : Fin (d + 1) → T} {A : Mat d}
    (hA : Blocks (c ∘ Fin.succ) false A) : Blocks c false (embed1 A) := by
  intro i j h
  simp only [Bool.false_eq_true, ↓reduceIte]
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩ <;>
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j, rfl⟩
  · rfl
  · exact absurd (embed1_zero_succ A j) h
  · exact absurd (embed1_succ_zero A i) h
  · rw [embed1_succ_succ] at h
    have e := hA i j h
    simp only [Bool.false_eq_true, ↓reduceIte] at e
    exact e

omit [DecidableEq T] in
theorem blocks_submatrix_succ {d : ℕ} {c : Fin (d + 1) → T} {y : Mat (d + 1)}
    (hb : Blocks c false y) : Blocks (c ∘ Fin.succ) false (y.submatrix Fin.succ Fin.succ) := by
  intro a b h
  have e := hb a.succ b.succ h
  simp only [Bool.false_eq_true, ↓reduceIte] at e ⊢
  exact e

omit [AddCommGroup T] [DecidableEq T] in
theorem det_of_col_zero {d : ℕ} {y : Mat (d + 1)} {l : ℂ}
    (h0 : ∀ i, y i 0 = if i = 0 then l else 0) :
    y.det = l * (y.submatrix Fin.succ Fin.succ).det := by
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  simp [h0, Fin.succ_ne_zero]

omit [AddCommGroup T] [DecidableEq T] in
theorem upper_embed1_conj {d : ℕ} {y : Mat (d + 1)} {l : ℂ}
    (h0 : ∀ i, y i 0 = if i = 0 then l else 0) {A B : Mat d}
    (h : (B * y.submatrix Fin.succ Fin.succ * A).IsUpperTriangular) :
    (embed1 B * y * embed1 A).IsUpperTriangular := by
  intro i j hij
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩
  · exact absurd hij (Fin.not_lt_zero _)
  rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j, rfl⟩
  · simp [Matrix.mul_apply, Fin.sum_univ_succ, h0, Fin.succ_ne_zero]
  · have := h (Fin.succ_lt_succ_iff.mp hij)
    simpa [Matrix.mul_apply, Fin.sum_univ_succ] using this

/-- An invertible block diagonal matrix is conjugate to an upper triangular matrix by an
invertible block diagonal matrix. -/
theorem exists_upper_linear :
    ∀ (d : ℕ) (c : Fin d → T) (x : Mat d), x.det ≠ 0 → Blocks c false x →
      ∃ h : GL (Fin d) ℂ, Blocks c false h.val ∧
        ((h⁻¹).val * x * h.val).IsUpperTriangular := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d IH =>
  intro c x hdet hb
  rcases d with _ | d
  · refine ⟨1, blocks_one c, ?_⟩
    intro i
    exact i.elim0
  · have hW : ∀ v ∈ classSpace c (c 0), x *ᵥ v ∈ classSpace c (c 0) :=
      fun v hv => mulVec_mem_classSpace hb hv
    obtain ⟨f, hfW, hf, μ, hμ⟩ := exists_eigen_of_stable x hW (classSpace_ne_bot c 0)
    obtain ⟨g, hgb, hgf⟩ := exists_conj_linear hf hfW
    have hμ0 : μ ≠ 0 := eigen_ne_zero hdet hf hμ
    set y := (g⁻¹).val * x * g.val with hy
    have hyb : Blocks c false y := blocks_mul c (blocks_mul c (blocks_inv c hgb) hb) hgb
    have h0 : ∀ i, y i 0 = if i = 0 then μ else 0 := conj_col_zero hgf hμ
    set y' := y.submatrix Fin.succ Fin.succ with hy'
    have hy'd : y'.det ≠ 0 := by
      intro h
      apply hdet
      rw [← det_conj g x, ← hy, det_of_col_zero h0, ← hy', h, mul_zero]
    obtain ⟨h', hh'b, hh'u⟩ :=
      IH d (by omega) (c ∘ Fin.succ) y' hy'd (blocks_submatrix_succ hyb)
    refine ⟨g * embed1GL h', ?_, ?_⟩
    · rw [Units.val_mul, embed1GL_val]
      exact blocks_mul c hgb (blocks_embed1 hh'b)
    · have e : ((g * embed1GL h')⁻¹).val * x * (g * embed1GL h').val =
          embed1 (h'⁻¹).val * y * embed1 h'.val := by
        rw [mul_inv_rev, Units.val_mul, Units.val_mul, embed1GL_inv_val, embed1GL_val, hy]
        simp only [Matrix.mul_assoc]
      rw [e]
      exact upper_embed1_conj h0 hh'u

end Linear

end AntiForm

/-- Every Levi subgroup of a classical dual group admits the triangularization of its block
diagonal elements required by `Triangularizable`. -/
theorem triangularizable {k : Kind} {n : ℕ} (L : Levi k n) : Triangularizable L := by
  classical
  intro U hU hb
  have hT : ∀ γ : Weight n, γ + γ = 0 → γ = 0 := by
    intro γ h
    funext y
    have := congrFun h y
    simp only [Pi.add_apply, Pi.zero_apply] at this ⊢
    omega
  have hUd : U.val.det ≠ 0 := fun h => by
    have := AntiForm.det_inv_mul_det U
    rw [h, mul_zero] at this
    exact zero_ne_one this
  by_cases hk : k = .linear
  · obtain ⟨h, hhb, hhu⟩ := AntiForm.exists_upper_linear (size k n)
      (fun a => restrict L (weight k n a)) U.val hUd hb
    refine ⟨h, fun hk' => absurd hk hk', hhb, ?_⟩
    rw [Units.val_mul, Units.val_mul]
    exact hhu
  · let S : AntiForm.Signs (size k n) :=
      ⟨gramSign k n, formSign k, gramSign_ne_zero, gramSign_rev, formSign_mul_self k⟩
    have hgram : gram k n = AntiForm.gramOf S := by
      ext a b
      exact (gram_apply a b).trans (AntiForm.gramOf_apply S a b).symm
    obtain ⟨hU1, hU2⟩ := hU hk
    have hc : ∀ a : Fin (size k n), restrict L (weight k n a.rev) = -restrict L (weight k n a) :=
      fun a => by rw [weight_rev hk, map_neg]
    obtain ⟨h, hhi, hhd, hhb, hhu⟩ := AntiForm.exists_upper hT (size k n) S
      (fun a => restrict L (weight k n a)) hc U.val
      (by unfold AntiForm.Iso; rw [← hgram]; exact hU1) hU2 hb
    refine ⟨h, fun _ => ⟨?_, hhd⟩, hhb, ?_⟩
    · have := hhi
      unfold AntiForm.Iso at this
      rwa [← hgram] at this
    · rw [Units.val_mul, Units.val_mul]
      exact hhu

end ClassicalAdjoint

end Langlands.Endoscopy.GenericIntertwining
