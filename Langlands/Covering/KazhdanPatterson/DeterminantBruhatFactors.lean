import Langlands.Covering.KazhdanPatterson.IntervalWeylLifts

/-! # Bruhat factors of a determinantly embedded general linear matrix -/

namespace Langlands.KazhdanPatterson

open Matrix (SpecialLinearGroup)
open Matrix.SpecialLinearGroup (toGL coeToGL_det)
open GeneralLinear (determinant monomialRepresentative)
open GeneralLinear.Iwasawa (diagonalUnits)

variable {m n : ℕ} {F : Type*} [Field F]

/-- Extending an increasing injection to the determinant coordinates preserves the order. -/
theorem determinantCoordinateEmbedding_strictMono (f : Fin m ↪ Fin n) (hf : StrictMono f) :
    StrictMono (determinantCoordinateEmbedding f) := by
  intro i j hij
  induction i using Fin.lastCases
  · exact (not_lt_of_ge (Fin.le_last _) hij).elim
  · rename_i i
    induction j using Fin.lastCases
    · simpa only [determinantCoordinateEmbedding_castSucc, determinantCoordinateEmbedding_last]
        using Fin.castSucc_lt_last (f i)
    · rename_i j
      have hij' : i < j := hij
      simpa only [determinantCoordinateEmbedding_castSucc, Fin.castSucc_lt_castSucc_iff] using hf hij'

private theorem last_not_mem_range_castSuccEmb : Fin.last m ∉ Set.range (Fin.castSuccEmb (n := m)) := by
  rintro ⟨i, hi⟩
  exact Fin.castSucc_ne_last i hi

/-- A determinant-one matrix is extended by a final identity entry. -/
theorem determinantEmbedding_toGL (g : SpecialLinearGroup (Fin m) F) :
    determinantEmbedding (toGL g) = slCoordinateEmbedding Fin.castSuccEmb g := by
  apply Subtype.ext
  apply Matrix.ext
  intro i j
  induction i using Fin.lastCases <;> induction j using Fin.lastCases
  · change determinantEmbedding (toGL g) (Fin.last m) (Fin.last m) =
      coordinateMatrixEmbedding Fin.castSuccEmb g.val (Fin.last m) (Fin.last m)
    rw [determinantEmbedding_last, coeToGL_det, inv_one,
      coordinateMatrixEmbedding_apply_outside _ _ _ _ (Or.inl last_not_mem_range_castSuccEmb), Matrix.one_apply_eq]
    rfl
  · rename_i j
    change determinantEmbedding (toGL g) (Fin.last m) j.castSucc =
      coordinateMatrixEmbedding Fin.castSuccEmb g.val (Fin.last m) j.castSucc
    rw [(determinantEmbedding_cross _ j).2,
      coordinateMatrixEmbedding_apply_outside _ _ _ _ (Or.inl last_not_mem_range_castSuccEmb), Matrix.one_apply]
    simp [Ne.symm (Fin.castSucc_ne_last j)]
  · rename_i i
    change determinantEmbedding (toGL g) i.castSucc (Fin.last m) =
      coordinateMatrixEmbedding Fin.castSuccEmb g.val i.castSucc (Fin.last m)
    rw [(determinantEmbedding_cross _ i).1,
      coordinateMatrixEmbedding_apply_outside _ _ _ _ (Or.inr last_not_mem_range_castSuccEmb), Matrix.one_apply]
    simp
  · rename_i i j
    change determinantEmbedding (toGL g) i.castSucc j.castSucc =
      coordinateMatrixEmbedding Fin.castSuccEmb g.val (Fin.castSuccEmb i) (Fin.castSuccEmb j)
    rw [determinantEmbedding_castSucc, coordinateMatrixEmbedding_apply_inside]
    rfl

/-- The determinant embedding sends upper-unipotent matrices into the next rank. -/
theorem determinantEmbedding_mem_upperUnipotent (u : GeneralLinear.upperUnipotent m F) :
    determinantEmbedding u.val ∈ slUpperUnipotent (m + 1) F := by
  let v : slUpperUnipotent m F := slUpperUnipotentEquiv.symm u
  have hu : toGL v.val = u.val := congrArg Subtype.val (slUpperUnipotentEquiv.apply_symm_apply u)
  rw [← hu, determinantEmbedding_toGL]
  exact slCoordinateEmbedding_mem_upperUnipotent Fin.castSuccEmb Fin.strictMono_castSucc v

/-- The determinant embedding appends an entry to an invertible diagonal matrix. -/
theorem determinantEmbedding_mem_diagonal {r : ℕ} (d : Fin r → Fˣ) :
    determinantEmbedding (diagonalUnits d) ∈ slDiagonalTorus r F := by
  apply (mem_slDiagonalTorus _ _ _).mpr
  intro i j hij
  induction i using Fin.lastCases <;> induction j using Fin.lastCases
  · exact (hij rfl).elim
  · rename_i j
    exact (determinantEmbedding_cross _ j).2
  · rename_i i
    exact (determinantEmbedding_cross _ i).1
  · rename_i i j
    rw [determinantEmbedding_castSucc]
    exact Matrix.diagonal_apply_ne _ (fun h => hij (congrArg Fin.castSucc h))

variable {r : ℕ}

/-- The last diagonal entry in simple-coroot coordinates is the inverse of the final parameter. -/
theorem slDiagonalCorootEquiv_last_entry (x : Fin (r + 1) → Fˣ) :
    (slDiagonalCorootEquiv (r + 1) F x).val (Fin.last (r + 1)) (Fin.last (r + 1)) =
      ((x (Fin.last r))⁻¹ : Fˣ).val := by
  change (Matrix.diagonal (fun i =>
    (((simpleCorootCoordinates (r + 1) Fˣ).symm x).val i).val)) _ _ = _
  rw [Matrix.diagonal_apply_eq]
  change (((Fin.cons 1 (Fin.snoc x 1) : Fin (r + 3) → Fˣ) (Fin.last (r + 1)).castSucc)⁻¹ *
    (Fin.cons 1 (Fin.snoc x 1) : Fin (r + 3) → Fˣ) (Fin.last (r + 1)).succ : Fˣ).val = _
  have hi : (Fin.last (r + 1)).castSucc = (Fin.last r).castSucc.succ := rfl
  simp only [hi, Fin.cons_succ, Fin.snoc_castSucc, Fin.snoc_last, mul_one]

/-- Bruhat factors of a determinant embedding whose Weyl permutation fixes the determinant
coordinate and whose last simple-coroot parameter is the determinant of the original matrix. -/
structure DeterminantBruhatFactors (g : GeneralLinear (r + 1) F) where
  left : slUpperUnipotent (r + 2) F
  diagonal : slDiagonalTorus (r + 1) F
  weyl : Equiv.Perm (Fin (r + 1))
  right : slUpperUnipotent (r + 2) F
  factorization : determinantEmbedding g = left.val * diagonal.val *
    weylMatrix (coordinatePermutationEmbedding (intervalCoordinateEmbedding 0 (by omega)) weyl) * right.val
  lastParameter : (slDiagonalCorootEquiv (r + 1) F).symm diagonal (Fin.last r) = determinant g

/-- A general linear Bruhat factorization with signed Weyl matrix and with the determinant
carried by its diagonal factor. -/
theorem exists_signedBruhatFactors (g : GeneralLinear (r + 1) F) :
    ∃ (w : Equiv.Perm (Fin (r + 1))) (d : Fin (r + 1) → Fˣ) (u v : GeneralLinear.upperUnipotent (r + 1) F),
      g = u.val * diagonalUnits d * toGL (weylMatrix w) * v.val ∧ determinant g = determinant (diagonalUnits d) := by
  obtain ⟨w, d, u, v, hg⟩ := GeneralLinear.exists_unipotent_mul_monomial_mul g
  obtain ⟨e, he⟩ := weylMatrix_monomial (F := F) w
  let b (i : Fin (r + 1)) := d (w.symm i) * (e (w.symm i))⁻¹
  have hb : diagonalUnits b * toGL (weylMatrix w) = monomialRepresentative w d := by
    rw [he, ← show monomialRepresentative (1 : Equiv.Perm (Fin (r + 1))) b = diagonalUnits b by
      simp [monomialRepresentative], mul_monomialRepresentative, one_mul]
    congr 1
    funext j
    simp [b]
  have hd (t : GeneralLinear.upperUnipotent (r + 1) F) : determinant t.val = 1 := by
    let z : slUpperUnipotent (r + 1) F := slUpperUnipotentEquiv.symm t
    have ht : toGL z.val = t.val := congrArg Subtype.val (slUpperUnipotentEquiv.apply_symm_apply t)
    rw [← ht, coeToGL_det]
  have hdet : determinant g = determinant (diagonalUnits b) := by
    rw [hg, ← hb, map_mul, map_mul, map_mul, hd u, hd v, coeToGL_det, mul_one, one_mul, mul_one]
  refine ⟨w, b, u, v, ?_, hdet⟩
  rw [hg, ← hb]
  simp only [mul_assoc]

private theorem exists_determinantBruhatFactors (g : GeneralLinear (r + 1) F) :
    Nonempty (DeterminantBruhatFactors g) := by
  obtain ⟨w, b, u, v, hg, hdet⟩ := exists_signedBruhatFactors g
  let t : slDiagonalTorus (r + 1) F := ⟨determinantEmbedding (diagonalUnits b), determinantEmbedding_mem_diagonal b⟩
  refine ⟨⟨⟨determinantEmbedding u.val, determinantEmbedding_mem_upperUnipotent u⟩, t, w,
    ⟨determinantEmbedding v.val, determinantEmbedding_mem_upperUnipotent v⟩, ?_, ?_⟩⟩
  · have hcast : (Fin.castSuccEmb (n := r + 1)) = intervalCoordinateEmbedding 0 (by omega) := by
      apply Function.Embedding.ext
      intro i
      exact Fin.ext (Nat.zero_add i.val).symm
    change determinantEmbedding g = determinantEmbedding u.val * determinantEmbedding (diagonalUnits b) *
      weylMatrix (coordinatePermutationEmbedding (intervalCoordinateEmbedding 0 (by omega)) w) *
        determinantEmbedding v.val
    rw [hg, map_mul, map_mul, map_mul, determinantEmbedding_toGL, hcast,
      slCoordinateEmbedding_interval_weylMatrix]
  · let x := (slDiagonalCorootEquiv (r + 1) F).symm t
    change x (Fin.last r) = determinant g
    have hlast := slDiagonalCorootEquiv_last_entry x
    rw [show slDiagonalCorootEquiv (r + 1) F x = t from MulEquiv.apply_symm_apply _ _] at hlast
    change determinantEmbedding (diagonalUnits b) (Fin.last (r + 1)) (Fin.last (r + 1)) = _ at hlast
    rw [determinantEmbedding_last, ← hdet] at hlast
    exact inv_injective (Units.ext hlast.symm)

/-- Choose Bruhat factors adapted to the determinant embedding. -/
noncomputable def determinantBruhatFactors (g : GeneralLinear (r + 1) F) : DeterminantBruhatFactors g :=
  Classical.choice (exists_determinantBruhatFactors g)

end Langlands.KazhdanPatterson
