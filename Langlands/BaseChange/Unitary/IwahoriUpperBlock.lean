import Langlands.BaseChange.Unitary.PrincipalSeriesRevTwist

/-! # Restriction of upper unipotent matrices to an interval -/

noncomputable section

set_option autoImplicit false

open Matrix

namespace Langlands.GeneralLinear

variable {R : Type*} [CommRing R] {k n : ℕ}

private theorem submatrix_mul_of_upper (ι : Fin k ↪ Fin n)
    (hinterval : ∀ a b j, ι a ≤ j → j ≤ ι b → j ∈ Set.range ι)
    {A B : Matrix (Fin n) (Fin n) R}
    (hA : ∀ i j, j < i → A i j = 0) (hB : ∀ i j, j < i → B i j = 0) :
    (A * B).submatrix ι ι = A.submatrix ι ι * B.submatrix ι ι := by
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.mul_apply]
  calc
    ∑ t : Fin n, A (ι i) t * B t (ι j) =
        ∑ t ∈ Finset.univ.map ι, A (ι i) t * B t (ι j) := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro t _ ht
      by_cases h : t < ι i
      · rw [hA _ _ h, zero_mul]
      · have ht' : ι j < t := by
          by_contra! h'
          obtain ⟨a, ha⟩ := hinterval i j t (le_of_not_gt h) h'
          exact ht (Finset.mem_map.mpr ⟨a, Finset.mem_univ _, ha⟩)
        rw [hB _ _ ht', mul_zero]
    _ = ∑ t : Fin k, A (ι i) (ι t) * B (ι t) (ι j) := Finset.sum_map _ _ _

variable (ι : Fin k ↪ Fin n) (hmono : StrictMono ι)
  (hinterval : ∀ a b j, ι a ≤ j → j ≤ ι b → j ∈ Set.range ι)

private def upperBlockUnit (g : upperUnipotent n R) : GL (Fin k) R where
  val := g.val.val.submatrix ι ι
  inv := (g⁻¹).val.val.submatrix ι ι
  val_inv := by
    rw [← submatrix_mul_of_upper ι hinterval
      ((mem_upperUnipotent_iff n R g.val).mp g.property).1
      ((mem_upperUnipotent_iff n R (g⁻¹).val).mp (g⁻¹).property).1]
    change (g.val * g.val⁻¹).val.submatrix ι ι = _
    rw [mul_inv_cancel, Units.val_one, Matrix.submatrix_one_embedding]
  inv_val := by
    rw [← submatrix_mul_of_upper ι hinterval
      ((mem_upperUnipotent_iff n R (g⁻¹).val).mp (g⁻¹).property).1
      ((mem_upperUnipotent_iff n R g.val).mp g.property).1]
    change (g.val⁻¹ * g.val).val.submatrix ι ι = _
    rw [inv_mul_cancel, Units.val_one, Matrix.submatrix_one_embedding]

/-- Restriction to a convex interval of coordinates is multiplicative on upper unipotents. -/
def upperBlock : upperUnipotent n R →* upperUnipotent k R where
  toFun g := ⟨upperBlockUnit ι hinterval g, (mem_upperUnipotent_iff k R _).mpr
    ⟨fun i j h => g.property.1 (hmono h), fun i => g.property.2 (ι i)⟩⟩
  map_one' := by
    apply Subtype.ext
    apply Units.ext
    exact Matrix.submatrix_one_embedding ι
  map_mul' g g' := by
    apply Subtype.ext
    apply Units.ext
    exact submatrix_mul_of_upper ι hinterval
      ((mem_upperUnipotent_iff n R g.val).mp g.property).1
      ((mem_upperUnipotent_iff n R g'.val).mp g'.property).1

@[simp]
theorem upperBlock_apply_val (g : upperUnipotent n R) (i j : Fin k) :
    (upperBlock ι hmono hinterval g).val.val i j = g.val.val (ι i) (ι j) := rfl

/-- On a reversal-stable interval, restriction commutes with the reverse conjugate
inverse transpose. -/
theorem upperBlock_revTwist (σ : R ≃+* R) (hrev : ∀ i, ι i.rev = (ι i).rev)
    (g : upperUnipotent n R) :
    revTwist σ (upperBlock ι hmono hinterval g).val =
      (upperBlock ι hmono hinterval
        ⟨revTwist σ g.val, revTwist_mem_upperUnipotent σ g.property⟩).val := by
  apply Units.ext
  ext i j
  rw [revTwist_entry, upperBlock_apply_val, revTwist_entry, ← hrev, ← hrev]
  rfl

end Langlands.GeneralLinear
