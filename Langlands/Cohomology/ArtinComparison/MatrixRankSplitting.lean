import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # Invertible minors, Schur complements and split cokernels of matrices -/

open Matrix

namespace Langlands.Cohomology.ArtinComparison

section Field

variable {𝕜 : Type*} [Field 𝕜] {I K : Type*} [Fintype I] [Fintype K]

/-- A matrix of rank `r` has `r` linearly independent rows. -/
theorem exists_linearIndependent_row_submatrix (M : Matrix I K 𝕜) :
    ∃ ρ : Fin M.rank → I, Function.Injective ρ ∧ LinearIndependent 𝕜 (M.submatrix ρ id).row := by
  obtain ⟨κ', a, ha, hspan, hli⟩ := exists_linearIndependent' 𝕜 M.row
  have : Fintype κ' := Fintype.ofInjective a ha
  have hcard : Fintype.card κ' = M.rank := by
    rw [M.rank_eq_finrank_span_row, ← hspan, finrank_span_eq_card hli]
  let eq : Fin M.rank ≃ κ' := (Fintype.equivFinOfCardEq hcard).symm
  exact ⟨a ∘ eq, ha.comp eq.injective, hli.comp _ eq.injective⟩

/-- A matrix of rank `r` has an invertible `r × r` minor. -/
theorem exists_isUnit_det_submatrix (M : Matrix I K 𝕜) :
    ∃ (ρ : Fin M.rank → I) (κ : Fin M.rank → K), Function.Injective ρ ∧
      IsUnit (M.submatrix ρ κ).det := by
  obtain ⟨ρ, hρ, hli⟩ := exists_linearIndependent_row_submatrix M
  have hN : (M.submatrix ρ id)ᵀ.rank = M.rank := by
    rw [rank_transpose, hli.rank_matrix, Fintype.card_fin]
  obtain ⟨κ, -, hκ⟩ := exists_linearIndependent_row_submatrix (M.submatrix ρ id)ᵀ
  refine ⟨ρ, κ ∘ Fin.cast hN.symm, hρ, ?_⟩
  have hli' : LinearIndependent 𝕜
      ((M.submatrix ρ id)ᵀ.submatrix (κ ∘ Fin.cast hN.symm) id).row :=
    hκ.comp _ (Fin.cast_injective _)
  have hunit := linearIndependent_row_iff_isUnit.mp hli'
  rw [← transpose_submatrix, submatrix_submatrix, Function.comp_id, Function.id_comp,
    isUnit_transpose] at hunit
  exact (isUnit_iff_isUnit_det _).mp hunit

/-- A matrix has an invertible square minor whose size is its rank, with injective row
selection. -/
theorem exists_rank_eq_isUnit_det_submatrix (M : Matrix I K 𝕜) :
    ∃ (r : ℕ) (ρ : Fin r → I) (κ : Fin r → K), M.rank = r ∧ Function.Injective ρ ∧
      IsUnit (M.submatrix ρ κ).det := by
  obtain ⟨ρ, κ, hρ, h⟩ := exists_isUnit_det_submatrix M
  exact ⟨M.rank, ρ, κ, rfl, hρ, h⟩

/-- **Schur complement of a matrix of rank `r`.** If a matrix `M` of rank at most `r` has an
invertible `r × r` minor `B = M_{ρκ}`, then `M = M_{·κ} B⁻¹ M_{ρ·}`. -/
theorem eq_mul_inv_mul_of_rank_le [DecidableEq K] {r : ℕ} (M : Matrix I K 𝕜) (ρ : Fin r → I)
    (κ : Fin r → K) (hrank : M.rank ≤ r) (hB : IsUnit (M.submatrix ρ κ).det) :
    M = M.submatrix id κ * (M.submatrix ρ κ)⁻¹ * M.submatrix ρ id := by
  classical
  have hMκ : M.submatrix id κ = M * (1 : Matrix K K 𝕜).submatrix id κ :=
    (mul_submatrix_one (Equiv.refl K) κ M).symm
  have hB' : M.submatrix ρ κ = (1 : Matrix I I 𝕜).submatrix ρ id * M.submatrix id κ :=
    (one_submatrix_mul ρ (Equiv.refl I) (M.submatrix id κ)).symm
  have hrB : (M.submatrix ρ κ).rank = r := by
    rw [rank_of_isUnit _ ((isUnit_iff_isUnit_det _).mpr hB), Fintype.card_fin]
  have hrκ : (M.submatrix id κ).rank = M.rank := by
    refine le_antisymm (hMκ ▸ rank_mul_le_left _ _) ?_
    calc M.rank ≤ r := hrank
      _ = (M.submatrix ρ κ).rank := hrB.symm
      _ ≤ (M.submatrix id κ).rank := hB' ▸ rank_mul_le_right _ _
  have hrange : LinearMap.range (M.submatrix id κ).mulVecLin = LinearMap.range M.mulVecLin := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ hrκ
    rw [hMκ, mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ _
  have hcol : ∀ k, ∃ c : Fin r → 𝕜, M.submatrix id κ *ᵥ c = M.col k := by
    intro k
    have hk : M.col k ∈ LinearMap.range (M.submatrix id κ).mulVecLin := by
      rw [hrange, ← mulVec_single_one]
      exact ⟨_, rfl⟩
    obtain ⟨c, hc⟩ := hk
    exact ⟨c, hc⟩
  choose c hc using hcol
  have hC : M = M.submatrix id κ * Matrix.of (fun a k => c k a) := by
    ext i k
    have := congrFun (hc k) i
    simp only [mulVec, dotProduct, col_apply] at this
    simp only [mul_apply, of_apply]
    exact this.symm
  have hρC : M.submatrix ρ id = M.submatrix ρ κ * Matrix.of (fun a k => c k a) := by
    calc M.submatrix ρ id = (1 : Matrix I I 𝕜).submatrix ρ id * M :=
          (one_submatrix_mul ρ (Equiv.refl I) M).symm
      _ = (1 : Matrix I I 𝕜).submatrix ρ id *
            (M.submatrix id κ * Matrix.of (fun a k => c k a)) := by rw [← hC]
      _ = _ := by rw [← Matrix.mul_assoc, ← hB']
  rw [hρC, Matrix.mul_assoc, ← Matrix.mul_assoc (M.submatrix ρ κ)⁻¹, nonsing_inv_mul _ hB,
    Matrix.one_mul]
  exact hC

end Field

section CommRing

variable {A : Type*} [CommRing A] {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K]
  [DecidableEq K]

/-- **Split cokernel from a Schur complement.** Let `Φ : Matrix I K A` have an invertible minor
`B = Φ_{ρκ}` with `ρ = e ∘ Sum.inl` for an equivalence `e : Fin r ⊕ Fin d ≃ I`, and suppose that
`Φ = Φ_{·κ} B⁻¹ Φ_{ρ·}`. Then there are matrices `P`, `Sg`, `Tm` with `P Φ = 0`, `P Sg = 1`
and `Sg P + Φ Tm = 1`; in particular the cokernel of `Φ` is free with basis indexed by `Fin d`. -/
theorem exists_splitting_of_eq_mul_inv_mul {r d : ℕ} (e : Fin r ⊕ Fin d ≃ I) (κ : Fin r → K)
    (Φ : Matrix I K A) (hB : IsUnit (Φ.submatrix (e ∘ Sum.inl) κ).det)
    (hΦ : Φ = Φ.submatrix id κ * (Φ.submatrix (e ∘ Sum.inl) κ)⁻¹ *
      Φ.submatrix (e ∘ Sum.inl) id) :
    ∃ (P : Matrix (Fin d) I A) (Sg : Matrix I (Fin d) A) (Tm : Matrix K I A),
      P * Φ = 0 ∧ P * Sg = 1 ∧ Sg * P + Φ * Tm = 1 := by
  set ρ : Fin r → I := e ∘ Sum.inl with hρdef
  set ι : Fin d → I := e ∘ Sum.inr with hιdef
  set B := Φ.submatrix ρ κ with hBdef
  have hρι : ∀ a b, ρ a ≠ ι b := fun a b h => by simpa [hρdef, hιdef] using e.injective h
  have hι : Function.Injective ι := e.injective.comp Sum.inr_injective
  -- selection matrices
  set Eρ : Matrix (Fin r) I A := (1 : Matrix I I A).submatrix ρ id with hEρ
  set Eι : Matrix (Fin d) I A := (1 : Matrix I I A).submatrix ι id with hEι
  set Fρ : Matrix I (Fin r) A := (1 : Matrix I I A).submatrix id ρ with hFρ
  set Fι : Matrix I (Fin d) A := (1 : Matrix I I A).submatrix id ι with hFι
  set Fκ : Matrix K (Fin r) A := (1 : Matrix K K A).submatrix id κ with hFκ
  have hEρΦ : Eρ * Φ = Φ.submatrix ρ id := one_submatrix_mul ρ (Equiv.refl I) Φ
  have hΦFκ : Φ * Fκ = Φ.submatrix id κ := mul_submatrix_one (Equiv.refl K) κ Φ
  have hEρΦκ : Eρ * Φ.submatrix id κ = B := one_submatrix_mul ρ (Equiv.refl I) _
  have hEιFι : Eι * Fι = 1 := (one_submatrix_mul ι (Equiv.refl I) Fι).trans (submatrix_one ι hι)
  have hEρFι : Eρ * Fι = 0 := by
    refine (one_submatrix_mul ρ (Equiv.refl I) Fι).trans ?_
    ext a b
    exact one_apply_ne (hρι a b)
  have hpart : Fι * Eι + Fρ * Eρ = 1 := by
    ext i j
    obtain ⟨p, rfl⟩ := e.surjective i
    obtain ⟨q, rfl⟩ := e.surjective j
    rw [Matrix.add_apply, mul_apply, mul_apply]
    simp only [hFι, hEι, hFρ, hEρ, submatrix_apply, id_eq, one_apply, hιdef, hρdef,
      Function.comp_apply, e.apply_eq_iff_eq]
    rcases p with p | p <;> rcases q with q | q <;>
      simp [mul_ite, Finset.sum_ite_eq']
  set Pr : Matrix I I A := Φ.submatrix id κ * B⁻¹ * Eρ with hPr
  have hPrΦ : Pr * Φ = Φ := by
    rw [hPr, Matrix.mul_assoc, hEρΦ]
    exact hΦ.symm
  have hEρPr : Eρ * Pr = Eρ := by
    rw [hPr, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hEρΦκ, mul_nonsing_inv _ hB,
      Matrix.one_mul]
  refine ⟨Eι * (1 - Pr), Fι, Fκ * B⁻¹ * Eρ, ?_, ?_, ?_⟩
  · rw [Matrix.mul_assoc, Matrix.sub_mul, Matrix.one_mul, hPrΦ, sub_self, Matrix.mul_zero]
  · rw [Matrix.mul_assoc, Matrix.sub_mul, Matrix.one_mul, hPr, Matrix.mul_assoc _ Eρ Fι,
      hEρFι, Matrix.mul_zero, sub_zero, hEιFι]
  · have hΦTm : Φ * (Fκ * B⁻¹ * Eρ) = Pr := by
      rw [hPr, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hΦFκ]
    rw [hΦTm, ← Matrix.mul_assoc, eq_sub_of_add_eq hpart, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc Fρ Eρ Pr,
      hEρPr]
    abel
end CommRing

section Defect

variable {A : Type*} [CommRing A] {I K : Type*} {r : ℕ}

/-- The **Schur defect** `det(B) Φ - Φ_{·κ} adj(B) Φ_{ρ·}` of a matrix `Φ` with respect to the
square minor `B = Φ_{ρκ}`. It vanishes when `Φ = Φ_{·κ} B⁻¹ Φ_{ρ·}` and `B` is invertible. -/
def schurDefect (Φ : Matrix I K A) (ρ : Fin r → I) (κ : Fin r → K) : Matrix I K A :=
  Matrix.of fun i k => (Φ.submatrix ρ κ).det * Φ i k -
    (Φ.submatrix id κ * (Φ.submatrix ρ κ).adjugate * Φ.submatrix ρ id) i k

theorem schurDefect_map {A' : Type*} [CommRing A'] (f : A →+* A') (Φ : Matrix I K A)
    (ρ : Fin r → I) (κ : Fin r → K) :
    (schurDefect Φ ρ κ).map f = schurDefect (Φ.map f) ρ κ := by
  ext i k
  have hdet : f (Φ.submatrix ρ κ).det = ((Φ.submatrix ρ κ).map f).det :=
    RingHom.map_det f (Φ.submatrix ρ κ)
  have hadj : (Φ.submatrix ρ κ).adjugate.map f = ((Φ.submatrix ρ κ).map f).adjugate :=
    RingHom.map_adjugate f (Φ.submatrix ρ κ)
  simp only [schurDefect, Matrix.map_apply, Matrix.of_apply, map_sub, map_mul, hdet,
    ← Matrix.submatrix_map]
  congr 1
  rw [← Matrix.map_apply (M := Φ.submatrix id κ * (Φ.submatrix ρ κ).adjugate *
    Φ.submatrix ρ id) (f := f), Matrix.map_mul, Matrix.map_mul, hadj]
  simp only [Matrix.submatrix_map]

theorem schurDefect_eq_zero_of_rank_le {𝕜 : Type*} [Field 𝕜] [Fintype I] [Fintype K]
    [DecidableEq K] (M : Matrix I K 𝕜) (ρ : Fin r → I) (κ : Fin r → K) (hrank : M.rank ≤ r)
    (hB : IsUnit (M.submatrix ρ κ).det) : schurDefect M ρ κ = 0 := by
  have h := eq_mul_inv_mul_of_rank_le M ρ κ hrank hB
  ext i k
  have h' := congrFun (congrFun h i) k
  simp only [schurDefect, Matrix.of_apply, Matrix.zero_apply]
  rw [sub_eq_zero, h', Matrix.inv_def, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply,
    smul_eq_mul, ← mul_assoc, Ring.mul_inverse_cancel _ hB, one_mul]

theorem eq_mul_inv_mul_of_schurDefect_eq_zero (Φ : Matrix I K A) (ρ : Fin r → I) (κ : Fin r → K)
    (hB : IsUnit (Φ.submatrix ρ κ).det) (h : schurDefect Φ ρ κ = 0) :
    Φ = Φ.submatrix id κ * (Φ.submatrix ρ κ)⁻¹ * Φ.submatrix ρ id := by
  ext i k
  have h' := congrFun (congrFun h i) k
  simp only [schurDefect, Matrix.of_apply, Matrix.zero_apply, sub_eq_zero] at h'
  rw [Matrix.inv_def, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, ← h',
    ← mul_assoc, Ring.inverse_mul_cancel _ hB, one_mul]

end Defect

end Langlands.Cohomology.ArtinComparison
