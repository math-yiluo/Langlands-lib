import Langlands.Covering.KazhdanPatterson.CoordinateEmbedding
import Langlands.Covering.KazhdanPatterson.Pullback

/-! # Compatibility of determinant and coordinate embeddings -/

namespace Langlands.KazhdanPatterson

open Matrix (SpecialLinearGroup)
open GeneralLinear (determinant)

variable {m n : ℕ} (f : Fin m ↪ Fin n)

/-- Extend a coordinate injection by sending the determinant coordinate to the last position. -/
def determinantCoordinateEmbedding : Fin (m + 1) ↪ Fin (n + 1) where
  toFun := Fin.lastCases (Fin.last n) (fun i => (f i).castSucc)
  inj' i j := by
    induction i using Fin.lastCases <;> induction j using Fin.lastCases
    · intro _
      rfl
    · rename_i j
      intro h
      exact (Fin.castSucc_ne_last (f j) (by simpa only [Fin.lastCases_last, Fin.lastCases_castSucc] using h.symm)).elim
    · simp
    · simp [f.injective.eq_iff]

@[simp]
theorem determinantCoordinateEmbedding_last : determinantCoordinateEmbedding f (Fin.last m) = Fin.last n := by
  change Fin.lastCases (Fin.last n) (fun i => (f i).castSucc) (Fin.last m) = Fin.last n
  simp

@[simp]
theorem determinantCoordinateEmbedding_castSucc (i : Fin m) :
    determinantCoordinateEmbedding f i.castSucc = (f i).castSucc := by
  change Fin.lastCases (Fin.last n) (fun j => (f j).castSucc) i.castSucc = (f i).castSucc
  simp

private theorem castSucc_mem_range_determinantCoordinateEmbedding (i : Fin n) :
    i.castSucc ∈ Set.range (determinantCoordinateEmbedding f) ↔ i ∈ Set.range f := by
  constructor
  · rintro ⟨j, hj⟩
    induction j using Fin.lastCases
    · rw [determinantCoordinateEmbedding_last] at hj
      exact (Fin.castSucc_ne_last i hj.symm).elim
    · exact ⟨_, Fin.castSucc_injective _ (by simpa only [determinantCoordinateEmbedding_castSucc] using hj)⟩
  · rintro ⟨j, rfl⟩
    exact ⟨j.castSucc, determinantCoordinateEmbedding_castSucc f j⟩

variable {R : Type*} [CommRing R]

/-- If either index is outside the inserted coordinates, the entry is the identity entry. -/
theorem coordinateMatrixEmbedding_apply_outside (A : Matrix (Fin m) (Fin m) R) (i j : Fin n)
    (h : i ∉ Set.range f ∨ j ∉ Set.range f) :
    coordinateMatrixEmbedding f A i j = (1 : Matrix (Fin n) (Fin n) R) i j := by
  let e := coordinateSumEquiv f
  obtain ⟨i, rfl⟩ := e.surjective i
  obtain ⟨j, rfl⟩ := e.surjective j
  change (Matrix.fromBlocks A 0 0 1).reindex e e (e i) (e j) = _
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.one_apply,
    e.injective.eq_iff]
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      exact (h.elim (fun h => h ⟨i, coordinateSumEquiv_inl f i⟩)
        (fun h => h ⟨j, coordinateSumEquiv_inl f j⟩)).elim
    | inr j => simp
  | inr i =>
    cases j <;> simp [Matrix.one_apply]

@[simp]
theorem glCoordinateEmbedding_determinant (g : GeneralLinear m R) :
    determinant (glCoordinateEmbedding f g) = determinant g :=
  Units.ext (coordinateMatrixEmbedding_det f g.val)

/-- The entries crossing the original block and the determinant coordinate are zero. -/
theorem determinantEmbedding_cross {k : ℕ} (g : GeneralLinear k R) (i : Fin k) :
    determinantEmbedding g i.castSucc (Fin.last k) = 0 ∧ determinantEmbedding g (Fin.last k) i.castSucc = 0 := by
  let e : Fin k ⊕ Fin 1 ≃ Fin (k + 1) := finSumFinEquiv
  let M := Matrix.fromBlocks g.val 0 0 (Matrix.scalar (Fin 1) (determinant g)⁻¹.val)
  have hinl : e (Sum.inl i) = i.castSucc := rfl
  have hinr : e (Sum.inr 0) = Fin.last k := by apply Fin.ext; simp [e]
  change (M.reindex e e) i.castSucc (Fin.last k) = 0 ∧ (M.reindex e e) (Fin.last k) i.castSucc = 0
  rw [← hinl, ← hinr]
  simp [M, Matrix.reindex_apply]

/-- Insertion into a larger linear group commutes with the determinant embedding when the
additional determinant coordinate is sent to the last position. -/
theorem determinantEmbedding_glCoordinateEmbedding (g : GeneralLinear m R) :
    determinantEmbedding (glCoordinateEmbedding f g) =
      slCoordinateEmbedding (determinantCoordinateEmbedding f) (determinantEmbedding g) := by
  apply Subtype.ext
  apply Matrix.ext
  intro i j
  induction i using Fin.lastCases <;> induction j using Fin.lastCases
  · change determinantEmbedding (glCoordinateEmbedding f g) (Fin.last n) (Fin.last n) =
      coordinateMatrixEmbedding (determinantCoordinateEmbedding f) (determinantEmbedding g).val _ _
    rw [← determinantCoordinateEmbedding_last f, coordinateMatrixEmbedding_apply_inside,
      determinantCoordinateEmbedding_last, determinantEmbedding_last, determinantEmbedding_last,
      glCoordinateEmbedding_determinant]
  · rename_i j
    have hzero := (determinantEmbedding_cross (glCoordinateEmbedding f g) j).2
    change determinantEmbedding (glCoordinateEmbedding f g) (Fin.last n) j.castSucc =
      coordinateMatrixEmbedding (determinantCoordinateEmbedding f) (determinantEmbedding g).val _ _
    rw [hzero]
    by_cases hj : j ∈ Set.range f
    · obtain ⟨j, rfl⟩ := hj
      rw [← determinantCoordinateEmbedding_last f, ← determinantCoordinateEmbedding_castSucc f j,
        coordinateMatrixEmbedding_apply_inside]
      exact (determinantEmbedding_cross g j).2.symm
    · rw [coordinateMatrixEmbedding_apply_outside _ _ _ _
        (Or.inr (mt (castSucc_mem_range_determinantCoordinateEmbedding f j).mp hj)), Matrix.one_apply]
      simp [Ne.symm (Fin.castSucc_ne_last j)]
  · rename_i i
    have hzero := (determinantEmbedding_cross (glCoordinateEmbedding f g) i).1
    change determinantEmbedding (glCoordinateEmbedding f g) i.castSucc (Fin.last n) =
      coordinateMatrixEmbedding (determinantCoordinateEmbedding f) (determinantEmbedding g).val _ _
    rw [hzero]
    by_cases hi : i ∈ Set.range f
    · obtain ⟨i, rfl⟩ := hi
      rw [← determinantCoordinateEmbedding_last f, ← determinantCoordinateEmbedding_castSucc f i,
        coordinateMatrixEmbedding_apply_inside]
      exact (determinantEmbedding_cross g i).1.symm
    · rw [coordinateMatrixEmbedding_apply_outside _ _ _ _
        (Or.inl (mt (castSucc_mem_range_determinantCoordinateEmbedding f i).mp hi)), Matrix.one_apply]
      simp
  · rename_i i j
    change determinantEmbedding (glCoordinateEmbedding f g) i.castSucc j.castSucc =
      coordinateMatrixEmbedding (determinantCoordinateEmbedding f) (determinantEmbedding g).val _ _
    rw [determinantEmbedding_castSucc]
    change coordinateMatrixEmbedding f g.val i j = _
    by_cases h : i ∈ Set.range f ∧ j ∈ Set.range f
    · obtain ⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩ := h
      rw [← determinantCoordinateEmbedding_castSucc f i, ← determinantCoordinateEmbedding_castSucc f j,
        coordinateMatrixEmbedding_apply_inside, coordinateMatrixEmbedding_apply_inside, determinantEmbedding_castSucc]
    · rw [not_and_or] at h
      have ho : i.castSucc ∉ Set.range (determinantCoordinateEmbedding f) ∨
          j.castSucc ∉ Set.range (determinantCoordinateEmbedding f) :=
        h.imp (mt (castSucc_mem_range_determinantCoordinateEmbedding f i).mp)
          (mt (castSucc_mem_range_determinantCoordinateEmbedding f j).mp)
      rw [coordinateMatrixEmbedding_apply_outside _ _ _ _ h, coordinateMatrixEmbedding_apply_outside _ _ _ _ ho]
      simp [Matrix.one_apply]

end Langlands.KazhdanPatterson
