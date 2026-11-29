import Langlands.Covering.KazhdanPatterson.DeterminantInsertion
import Langlands.Representation.Whittaker.Iwasawa

/-! # Composition, disjointness and diagonals for coordinate insertion -/

namespace Langlands.KazhdanPatterson

open Matrix (SpecialLinearGroup)
open GeneralLinear.Iwasawa (diagonalUnits)

variable {l m n : ℕ} {R : Type*} [CommRing R]

/-- Successive insertions are the insertion for the composite coordinate injection. -/
theorem coordinateMatrixEmbedding_comp (f : Fin l ↪ Fin m) (g : Fin m ↪ Fin n) :
    (coordinateMatrixEmbedding (R := R) g).comp (coordinateMatrixEmbedding f) =
      coordinateMatrixEmbedding (f.trans g) := by
  apply MonoidHom.ext
  intro A
  apply Matrix.ext
  intro i j
  change coordinateMatrixEmbedding g (coordinateMatrixEmbedding f A) i j =
    coordinateMatrixEmbedding (f.trans g) A i j
  have hr (k : Fin m) : g k ∈ Set.range (f.trans g) ↔ k ∈ Set.range f := by
    simp only [Set.mem_range, Function.Embedding.trans_apply, g.injective.eq_iff]
  have hs : Set.range (f.trans g) ⊆ Set.range g := by
    rintro _ ⟨k, rfl⟩
    exact ⟨f k, rfl⟩
  by_cases h : i ∈ Set.range g ∧ j ∈ Set.range g
  · obtain ⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩ := h
    rw [coordinateMatrixEmbedding_apply_inside]
    by_cases h' : i ∈ Set.range f ∧ j ∈ Set.range f
    · obtain ⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩ := h'
      exact (coordinateMatrixEmbedding_apply_inside f A i j).trans
        (coordinateMatrixEmbedding_apply_inside (f.trans g) A i j).symm
    · rw [not_and_or] at h'
      rw [coordinateMatrixEmbedding_apply_outside _ _ _ _ h', coordinateMatrixEmbedding_apply_outside _ _ _ _
        (h'.imp (mt (hr i).mp) (mt (hr j).mp))]
      simp only [Matrix.one_apply, g.injective.eq_iff]
  · rw [not_and_or] at h
    rw [coordinateMatrixEmbedding_apply_outside _ _ _ _ h,
      coordinateMatrixEmbedding_apply_outside _ _ _ _ (h.imp (fun hi h' => hi (hs h')) (fun hj h' => hj (hs h')))]

/-- Composition of general-linear coordinate insertions. -/
theorem glCoordinateEmbedding_comp (f : Fin l ↪ Fin m) (g : Fin m ↪ Fin n) :
    (glCoordinateEmbedding (R := R) g).comp (glCoordinateEmbedding f) =
      glCoordinateEmbedding (f.trans g) := by
  apply MonoidHom.ext
  intro A
  apply Units.ext
  exact DFunLike.congr_fun (coordinateMatrixEmbedding_comp (R := R) f g) A.val

/-- Composition of special-linear coordinate insertions. -/
theorem slCoordinateEmbedding_comp (f : Fin l ↪ Fin m) (g : Fin m ↪ Fin n) :
    (slCoordinateEmbedding (R := R) g).comp (slCoordinateEmbedding f) =
      slCoordinateEmbedding (f.trans g) := by
  apply MonoidHom.ext
  intro A
  apply Subtype.ext
  exact DFunLike.congr_fun (coordinateMatrixEmbedding_comp (R := R) f g) A.val

private theorem coordinateMatrix_sub_one_mul (f : Fin m ↪ Fin n) (g : Fin l ↪ Fin n)
    (h : Disjoint (Set.range f) (Set.range g)) (A : Matrix (Fin m) (Fin m) R) (B : Matrix (Fin l) (Fin l) R) :
    (coordinateMatrixEmbedding f A - 1) * (coordinateMatrixEmbedding g B - 1) = 0 := by
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_apply, Matrix.zero_apply]
  apply Finset.sum_eq_zero
  intro k _
  simp only [Matrix.sub_apply]
  by_cases hk : k ∈ Set.range f
  · have hg : k ∉ Set.range g := fun hkg => Set.disjoint_left.mp h hk hkg
    rw [coordinateMatrixEmbedding_apply_outside g B k j (Or.inl hg), sub_self, mul_zero]
  · rw [coordinateMatrixEmbedding_apply_outside f A i k (Or.inr hk), sub_self, zero_mul]

/-- Inserted matrices on disjoint coordinates commute. -/
theorem coordinateMatrixEmbedding_commute (f : Fin m ↪ Fin n) (g : Fin l ↪ Fin n)
    (h : Disjoint (Set.range f) (Set.range g)) (A : Matrix (Fin m) (Fin m) R) (B : Matrix (Fin l) (Fin l) R) :
    Commute (coordinateMatrixEmbedding f A) (coordinateMatrixEmbedding g B) := by
  let C := coordinateMatrixEmbedding f A - 1
  let D := coordinateMatrixEmbedding g B - 1
  have hC : coordinateMatrixEmbedding f A = C + 1 := (sub_add_cancel _ _).symm
  have hD : coordinateMatrixEmbedding g B = D + 1 := (sub_add_cancel _ _).symm
  have hCD : C * D = 0 := coordinateMatrix_sub_one_mul f g h A B
  have hDC : D * C = 0 := coordinateMatrix_sub_one_mul g f h.symm B A
  show coordinateMatrixEmbedding f A * coordinateMatrixEmbedding g B = _
  rw [hC, hD]
  simp only [add_mul, mul_add, hCD, hDC, one_mul, mul_one, zero_add]
  ac_rfl

/-- Two general-linear groups inserted on disjoint coordinates commute. -/
theorem glCoordinateEmbedding_commute (f : Fin m ↪ Fin n) (g : Fin l ↪ Fin n)
    (h : Disjoint (Set.range f) (Set.range g)) (A : GeneralLinear m R) (B : GeneralLinear l R) :
    Commute (glCoordinateEmbedding f A) (glCoordinateEmbedding g B) := by
  apply Units.ext
  exact (coordinateMatrixEmbedding_commute f g h A.val B.val).eq

variable {F : Type*} [Field F] (f : Fin m ↪ Fin n)

/-- Extend the tuple of diagonal units by ones at the omitted coordinates. -/
noncomputable def coordinateDiagonalParameters (t : Fin m → Fˣ) (i : Fin n) : Fˣ := by
  classical
  exact if h : i ∈ Set.range f then t h.choose else 1

@[simp]
theorem coordinateDiagonalParameters_inside (t : Fin m → Fˣ) (i : Fin m) :
    coordinateDiagonalParameters f t (f i) = t i := by
  classical
  have hi : f i ∈ Set.range f := ⟨i, rfl⟩
  rw [coordinateDiagonalParameters, dite_eq_left hi, f.injective hi.choose_spec]

theorem coordinateDiagonalParameters_outside (t : Fin m → Fˣ) {i : Fin n} (hi : i ∉ Set.range f) :
    coordinateDiagonalParameters f t i = 1 := by
  classical
  rw [coordinateDiagonalParameters, dite_eq_right hi]

/-- Inserting an invertible diagonal matrix extends its tuple by ones. -/
theorem glCoordinateEmbedding_diagonalUnits (t : Fin m → Fˣ) :
    glCoordinateEmbedding f (diagonalUnits t) = diagonalUnits (coordinateDiagonalParameters f t) := by
  apply Units.ext
  apply Matrix.ext
  intro i j
  change coordinateMatrixEmbedding f (Matrix.diagonal (fun k => (t k : F))) i j =
    Matrix.diagonal (fun k => (coordinateDiagonalParameters f t k : F)) i j
  by_cases h : i ∈ Set.range f ∧ j ∈ Set.range f
  · obtain ⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩ := h
    rw [coordinateMatrixEmbedding_apply_inside]
    simp only [Matrix.diagonal_apply, f.injective.eq_iff, coordinateDiagonalParameters_inside]
  · rw [not_and_or] at h
    rw [coordinateMatrixEmbedding_apply_outside _ _ _ _ h]
    by_cases hij : i = j
    · subst j
      rw [Matrix.one_apply_eq, Matrix.diagonal_apply_eq, coordinateDiagonalParameters_outside f t (h.elim id id)]
      rfl
    · rw [Matrix.one_apply_ne hij, Matrix.diagonal_apply_ne _ hij]

end Langlands.KazhdanPatterson
