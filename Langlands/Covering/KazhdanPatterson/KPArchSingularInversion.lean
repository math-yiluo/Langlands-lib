import Langlands.Covering.KazhdanPatterson.KPArchRadialWeight
import Langlands.Group.StarPolarIwasawa

/-! # Singular squares under inversion and unitary multiplication -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson.KPArchRadial
open Matrix Finset

variable {k n : ℕ}
local notation:max "Mat" r:max => Matrix (Fin r) (Fin r) ℂ
local notation:max "Uni" r:max => Matrix.unitaryGroup (Fin r) ℂ

def realDiag (s : Fin k → ℝ) : Mat k := diagonal fun i => (s i : ℂ)

@[simp] theorem realDiag_star (s : Fin k → ℝ) : (realDiag s)ᴴ = realDiag s := by
  rw [realDiag, diagonal_conjTranspose]
  congr 1
  ext i
  simp

theorem realDiag_mul (s t : Fin k → ℝ) : realDiag s * realDiag t = realDiag (s*t) := by
  simp [realDiag, diagonal_mul_diagonal]

theorem realDiag_mul_inv {s : Fin k → ℝ} (hs : ∀ i, 0 < s i) :
    realDiag s * realDiag s⁻¹ = 1 := by
  rw [realDiag_mul]
  have h : s * s⁻¹ = 1 := funext fun i => mul_inv_cancel₀ (hs i).ne'
  rw [h]
  simp [realDiag, diagonal_one]

/-- Singular value coordinates adapted to the Gram matrix of the transpose. -/
def singularMatrix (U V : Uni k) (s : Fin k → ℝ) : Mat k :=
  (U.val * realDiag s * V.val)ᵀ

theorem singularMatrix_hasSingularSquares (U V : Uni k) (s : Fin k → ℝ) :
    HasSingularSquares (singularMatrix U V s) (s ^ 2) := by
  have hv : V.val * V.valᴴ = 1 := V.property.2
  refine ⟨U, ?_⟩
  change rowGram _ = U.val * realDiag (s ^ 2) * U.valᴴ
  rw [rowGram, singularMatrix, transpose_transpose, conjTranspose_mul, conjTranspose_mul,
    realDiag_star, sq, ← realDiag_mul]
  simp only [mul_assoc]
  rw [← mul_assoc V.val V.valᴴ, hv, one_mul]

theorem singularMatrix_inv {s : Fin k → ℝ} (hs : ∀ i, 0 < s i) (U V : Uni k) :
    (singularMatrix U V s)⁻¹ = singularMatrix V⁻¹ U⁻¹ s⁻¹ := by
  have hv : V.val * V.valᴴ = 1 := V.property.2
  have hu : U.val * U.valᴴ = 1 := U.property.2
  have he : (U.val * realDiag s * V.val)⁻¹ = V.valᴴ * realDiag s⁻¹ * U.valᴴ := by
    apply Matrix.inv_eq_right_inv
    simp only [mul_assoc]
    rw [← mul_assoc V.val V.valᴴ, hv, one_mul]
    rw [← mul_assoc (realDiag s), realDiag_mul_inv hs, one_mul, hu]
  rw [singularMatrix, ← transpose_nonsing_inv, he]
  rfl

theorem HasSingularSquares.exists_singularMatrix {T : Mat k} {s : Fin k → ℝ}
    (hs : ∀ i, 0 < s i) (h : HasSingularSquares T (s^2)) :
    ∃ U V : Uni k, T = singularMatrix U V s := by
  obtain ⟨U,hu⟩ := h
  change Tᵀ * Tᵀᴴ = U.val * realDiag (s^2) * U.valᴴ at hu
  have hl : U.valᴴ * U.val = 1 := U.property.1
  have hr : U.val * U.valᴴ = 1 := U.property.2
  let V := realDiag s⁻¹ * U.valᴴ * Tᵀ
  have hv : V ∈ Matrix.unitaryGroup (Fin k) ℂ := by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose]
    have h1 : realDiag s⁻¹ * realDiag s = 1 := mul_eq_one_comm.mp (realDiag_mul_inv hs)
    unfold V
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, realDiag_star,
      mul_assoc _ Tᵀ, ← mul_assoc Tᵀ, hu, sq, ← realDiag_mul]
    simp only [mul_assoc]
    rw [← mul_assoc U.valᴴ U.val, hl, one_mul, ← mul_assoc U.valᴴ U.val, hl, one_mul]
    rw [realDiag_mul_inv hs, mul_one, h1]
  refine ⟨U, ⟨V,hv⟩, ?_⟩
  change T = (U.val * realDiag s * (realDiag s⁻¹ * U.valᴴ * Tᵀ))ᵀ
  rw [mul_assoc, mul_assoc (realDiag s⁻¹), ← mul_assoc (realDiag s),
    realDiag_mul_inv hs, one_mul, ← mul_assoc, hr, one_mul, transpose_transpose]

theorem HasSingularSquares.inv {T : Mat k} {x : Fin k → ℝ}
    (hx : ∀ i, 0 < x i) (h : HasSingularSquares T x) : HasSingularSquares T⁻¹ x⁻¹ := by
  let s := fun i => Real.sqrt (x i)
  have hs : ∀ i, 0 < s i := fun i => Real.sqrt_pos.mpr (hx i)
  have he : s ^ 2 = x := funext fun i => Real.sq_sqrt (hx i).le
  rw [← he] at h ⊢
  obtain ⟨U,V,rfl⟩ := h.exists_singularMatrix hs
  rw [singularMatrix_inv hs, ← inv_pow]
  exact singularMatrix_hasSingularSquares _ _ _

theorem HasSingularSquares.mul_unitary {T : Mat k} {x : Fin k → ℝ}
    (h : HasSingularSquares T x) (L R : Uni k) :
    HasSingularSquares (L.val * T * R.val) x := by
  obtain ⟨U,hU⟩ := h
  have hl : L.valᵀ * L.valᵀᴴ = 1 := (transpose_mem_unitaryGroup_iff.mpr L.property).2
  let V : Uni k := ⟨R.valᵀ, transpose_mem_unitaryGroup_iff.mpr R.property⟩
  refine ⟨V * U, ?_⟩
  change rowGram _ = R.valᵀ * U.val * realDiag x * (R.valᵀ * U.val)ᴴ
  change Tᵀ * Tᵀᴴ = U.val * realDiag x * U.valᴴ at hU
  rw [rowGram, transpose_mul, transpose_mul, conjTranspose_mul, conjTranspose_mul,
    conjTranspose_mul]
  simp only [mul_assoc]
  rw [← mul_assoc L.valᵀ L.valᵀᴴ, hl, one_mul]
  rw [← mul_assoc Tᵀ, hU]
  simp only [mul_assoc]

theorem HasSingularSquares.isUnit {T : Mat k} {x : Fin k → ℝ}
    (hx : ∀ i, 0 < x i) (h : HasSingularSquares T x) : IsUnit T := by
  have hu : IsUnit (rowGram T) := by
    rw [Matrix.isUnit_iff_isUnit_det, h.det_rowGram, isUnit_iff_ne_zero]
    exact_mod_cast (prod_pos fun i _ => hx i).ne'
  exact (isUnit_transpose T).mp (isUnit_of_mul_isUnit_left hu)

/-- Complex matrices with all squared singular values in the given interval. -/
def singularBox (k : ℕ) (a b : ℝ) : Set (Mat k) :=
  {T | ∃ x : Fin k → ℝ, (∀ i, x i ∈ Set.Icc a b) ∧ HasSingularSquares T x}

theorem isUnit_of_mem_singularBox {a b : ℝ} (ha : 0 < a) {T : Mat k}
    (hT : T ∈ singularBox k a b) : IsUnit T := by
  obtain ⟨_,hx,h⟩ := hT
  exact h.isUnit fun i => ha.trans_le (hx i).1

theorem isCompact_singularBox (k : ℕ) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    IsCompact (singularBox k a b) := by
  let : CompactSpace (Uni k) :=
    isCompact_iff_compactSpace.mp Group.StarPolarCyclic.isCompact_unitaryGroup
  let D := (Set.univ : Set ((Uni k) × (Uni k))) ×ˢ
    Set.Icc (fun _ : Fin k => a) (fun _ => b)
  let F := fun p : ((Uni k) × (Uni k)) × (Fin k → ℝ) =>
    singularMatrix p.1.1 p.1.2 (fun i => Real.sqrt (p.2 i))
  have hF : Continuous F := by
    unfold F singularMatrix realDiag
    apply Continuous.matrix_transpose
    apply Continuous.mul _ (by fun_prop)
    apply Continuous.mul (by fun_prop)
    exact Continuous.matrix_diagonal (by fun_prop)
  have he : singularBox k a b = F '' D := by
    ext T
    constructor
    · rintro ⟨x,hx,h⟩
      have hx' : ∀ i, 0 < x i := fun i => ha.trans_le (hx i).1
      let s := fun i => Real.sqrt (x i)
      have hs : ∀ i, 0 < s i := fun i => Real.sqrt_pos.mpr (hx' i)
      have hs' : s ^ 2 = x := funext fun i => Real.sq_sqrt (hx' i).le
      rw [← hs'] at h
      obtain ⟨U,V,hT⟩ := h.exists_singularMatrix hs
      exact ⟨((U,V),x), ⟨Set.mem_univ _, fun i => (hx i).1, fun i => (hx i).2⟩, hT.symm⟩
    · rintro ⟨⟨⟨U,V⟩,x⟩, ⟨_,hl,hu⟩, rfl⟩
      refine ⟨x, fun i => ⟨hl i, hu i⟩, ?_⟩
      have hs : (fun i => Real.sqrt (x i)) ^ 2 = x :=
        funext fun i => Real.sq_sqrt (ha.le.trans (hl i))
      have h := singularMatrix_hasSingularSquares U V (fun i => Real.sqrt (x i))
      rw [hs] at h
      exact h
  rw [he]
  exact (isCompact_univ.prod isCompact_Icc).image hF

end Langlands.KazhdanPatterson.KPArchRadial
