import Langlands.Group.GL.Transvection
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Logic.Equiv.Set

/-! # Matrix group embeddings supported on a coordinate subset -/

namespace Langlands.KazhdanPatterson

open Matrix (SpecialLinearGroup)

variable {m n : ℕ} (f : Fin m ↪ Fin n)

/-- The chosen coordinates followed by their complement. -/
noncomputable def coordinateSumEquiv : Fin m ⊕ ((Set.range f)ᶜ : Set (Fin n)) ≃ Fin n := by
  classical
  exact (Equiv.sumCongr (Equiv.ofInjective f f.injective) (Equiv.refl _)).trans
    (@Equiv.sumCompl _ (Set.range f) (Classical.decPred _))

@[simp]
theorem coordinateSumEquiv_inl (i : Fin m) : coordinateSumEquiv f (Sum.inl i) = f i := rfl

@[simp]
theorem coordinateSumEquiv_inr (i : ((Set.range f)ᶜ : Set (Fin n))) :
    coordinateSumEquiv f (Sum.inr i) = i.val := rfl

section Matrix

variable {R : Type*} [CommRing R]

/-- Insert an identity on the complementary coordinates, combining the two blocks according
to the coordinate injection. -/
noncomputable def coordinateMatrixEmbedding : Matrix (Fin m) (Fin m) R →* Matrix (Fin n) (Fin n) R := by
  classical
  let e := Matrix.reindexRingEquiv R (coordinateSumEquiv f)
  exact {
    toFun := fun A => e (Matrix.fromBlocks A 0 0 1)
    map_one' := by
      change e (Matrix.fromBlocks 1 0 0 1) = 1
      rw [Matrix.fromBlocks_one, map_one]
    map_mul' := fun A B => by
      change e (Matrix.fromBlocks (A * B) 0 0 1) =
        e (Matrix.fromBlocks A 0 0 1) * e (Matrix.fromBlocks B 0 0 1)
      rw [← map_mul]
      congr 1
      simp [Matrix.fromBlocks_multiply] }

/-- The inserted block retains its entries. -/
@[simp]
theorem coordinateMatrixEmbedding_apply_inside (A : Matrix (Fin m) (Fin m) R) (i j : Fin m) :
    coordinateMatrixEmbedding f A (f i) (f j) = A i j := by
  change (Matrix.fromBlocks A 0 0 1).reindex (coordinateSumEquiv f) (coordinateSumEquiv f) (f i) (f j) = _
  have hinv (k : Fin m) : (coordinateSumEquiv f).symm (f k) = Sum.inl k :=
    (coordinateSumEquiv f).symm_apply_eq.mpr (coordinateSumEquiv_inl f k)
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, hinv, Matrix.fromBlocks_apply₁₁]

theorem coordinateMatrixEmbedding_injective :
    Function.Injective (coordinateMatrixEmbedding (R := R) f) := by
  intro A B he
  ext i j
  simpa only [coordinateMatrixEmbedding_apply_inside] using
    congrArg (fun C : Matrix (Fin n) (Fin n) R => C (f i) (f j)) he

/-- The inserted identity block preserves the determinant. -/
@[simp]
theorem coordinateMatrixEmbedding_det (A : Matrix (Fin m) (Fin m) R) :
    (coordinateMatrixEmbedding f A).det = A.det := by
  classical
  change ((Matrix.fromBlocks A 0 0 1).reindex (coordinateSumEquiv f) (coordinateSumEquiv f)).det = _
  rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]

/-- The matrix embedding sends a transvection to the transvection on the two image coordinates. -/
@[simp]
theorem coordinateMatrixEmbedding_transvection (i j : Fin m) (a : R) :
    coordinateMatrixEmbedding f (Matrix.transvection i j a) = Matrix.transvection (f i) (f j) a := by
  classical
  let T : Type := ((Set.range f)ᶜ : Set (Fin n))
  have h : Matrix.fromBlocks (Matrix.transvection i j a) 0 0 (1 : Matrix T T R) =
      Matrix.transvection (Sum.inl i) (Sum.inl j) a := by
    ext ii jj
    cases ii <;> cases jj <;> simp [Matrix.transvection, Matrix.one_apply, Matrix.single_apply]
  let e := Matrix.reindexRingEquiv R (coordinateSumEquiv f)
  change e (Matrix.fromBlocks (Matrix.transvection i j a) 0 0 1) = _
  rw [h, Matrix.transvection, Matrix.transvection, map_add, map_one]
  congr 1
  change (Matrix.single (Sum.inl i) (Sum.inl j) a).submatrix
    (coordinateSumEquiv f).symm (coordinateSumEquiv f).symm = _
  simp only [Matrix.submatrix_single_equiv, Equiv.symm_symm, coordinateSumEquiv_inl]

/-- The coordinate insertion on matrix units. -/
noncomputable def glCoordinateEmbedding : GeneralLinear m R →* GeneralLinear n R :=
  Units.map (coordinateMatrixEmbedding f)

theorem glCoordinateEmbedding_injective : Function.Injective (glCoordinateEmbedding (R := R) f) :=
  Units.map_injective (coordinateMatrixEmbedding_injective f)

/-- The coordinate insertion on determinant-one matrices. -/
noncomputable def slCoordinateEmbedding : SpecialLinearGroup (Fin m) R →* SpecialLinearGroup (Fin n) R where
  toFun g := ⟨coordinateMatrixEmbedding f g.val, (coordinateMatrixEmbedding_det f g.val).trans g.property⟩
  map_one' := Subtype.ext (map_one (coordinateMatrixEmbedding f))
  map_mul' g h := Subtype.ext (map_mul (coordinateMatrixEmbedding f) g.val h.val)

@[simp]
theorem slCoordinateEmbedding_toGL (g : SpecialLinearGroup (Fin m) R) :
    SpecialLinearGroup.toGL (slCoordinateEmbedding f g) = glCoordinateEmbedding f (SpecialLinearGroup.toGL g) :=
  Units.ext rfl

theorem slCoordinateEmbedding_injective : Function.Injective (slCoordinateEmbedding (R := R) f) := by
  intro g h he
  exact Subtype.ext (coordinateMatrixEmbedding_injective f (congrArg Subtype.val he))

end Matrix

variable {F : Type*} [Field F]

@[simp]
theorem slCoordinateEmbedding_transvection {i j : Fin m} (hij : i ≠ j) (a : F) :
    slCoordinateEmbedding f (SpecialLinearGroup.transvection hij a) =
      SpecialLinearGroup.transvection (f.injective.ne hij) a :=
  Subtype.ext (coordinateMatrixEmbedding_transvection f i j a)

end Langlands.KazhdanPatterson
