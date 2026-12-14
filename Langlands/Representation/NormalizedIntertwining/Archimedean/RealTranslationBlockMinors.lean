import Langlands.Representation.Archimedean.ComplexJacquetTranslationMinors

/-! # Exterior minors in a pair of ordered blocks -/
set_option autoImplicit false
noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean
open Langlands.Archimedean.JacquetTranslation
open scoped Matrix

/-- Two ordered ranges of coordinates, in increasing order within each range. -/
structure TranslationSplit (n a b : ℕ) where
  left : Fin a ↪o Fin n
  right : Fin b ↪o Fin n
  sep : ∀ i j, left i < right j

namespace TranslationSplit
variable {n a b p q : ℕ} (d : TranslationSplit n a b)

private def joinedEnum (S : Sub a p) (T : Sub b q) : Fin (p+q) ↪o Fin n :=
  OrderEmbedding.ofStrictMono (Fin.append (fun i => d.left (enum S i))
    (fun j => d.right (enum T j))) (by
      intro i j
      induction i using Fin.addCases <;> induction j using Fin.addCases
      · intro h
        rw [Fin.append_left, Fin.append_left]
        exact d.left.strictMono ((enum S).strictMono (h))
      · intro _
        rw [Fin.append_left, Fin.append_right]
        apply d.sep
      · intro h; simp only [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd] at h; omega
      · intro h
        rw [Fin.append_right, Fin.append_right]
        exact d.right.strictMono ((enum T).strictMono (by simpa using h)))

/-- Concatenation of two exterior basis indices. -/
def join (S : Sub a p) (T : Sub b q) : Sub n (p+q) :=
  Set.powersetCard.ofFinEmbEquiv (d.joinedEnum S T)

theorem join_left (S : Sub a p) (T : Sub b q) (i : Fin p) :
    enum (d.join S T) (Fin.castAdd q i) = d.left (enum S i) := by
  rw [join, enum, Equiv.symm_apply_apply]
  exact Fin.append_left (fun i => d.left (enum S i)) (fun j => d.right (enum T j)) i

theorem join_right (S : Sub a p) (T : Sub b q) (j : Fin q) :
    enum (d.join S T) (Fin.natAdd p j) = d.right (enum T j) := by
  rw [join, enum, Equiv.symm_apply_apply]
  exact Fin.append_right (fun i => d.left (enum S i)) (fun j => d.right (enum T j)) j

theorem join_injective {S S' : Sub a p} {T T' : Sub b q} (h : d.join S T = d.join S' T') :
    S = S' ∧ T = T' := by
  constructor
  · apply Set.powersetCard.ofFinEmbEquiv.symm.injective
    ext i : 1
    change enum S i = enum S' i
    apply d.left.injective
    rw [← join_left d S T, h, join_left]
  · apply Set.powersetCard.ofFinEmbEquiv.symm.injective
    ext j : 1
    change enum T j = enum T' j
    apply d.right.injective
    rw [← join_right d S T, h, join_right]

theorem mem_join (S : Sub a p) (T : Sub b q) (x : Fin n) :
    x ∈ (d.join S T).val ↔ (∃ i ∈ S.val, d.left i = x) ∨ ∃ j ∈ T.val, d.right j = x := by
  rw [mem_iff_exists_enum]
  constructor
  · rintro ⟨k, rfl⟩
    induction k using Fin.addCases
    · rename_i i
      exact Or.inl ⟨_, (mem_iff_exists_enum S _).mpr ⟨i,rfl⟩, (d.join_left S T i).symm⟩
    · rename_i j
      exact Or.inr ⟨_, (mem_iff_exists_enum T _).mpr ⟨j,rfl⟩, (d.join_right S T j).symm⟩
  · rintro (⟨i,hi,rfl⟩|⟨j,hj,rfl⟩)
    · obtain ⟨k,rfl⟩ := (mem_iff_exists_enum S i).mp hi
      exact ⟨_, d.join_left S T k⟩
    · obtain ⟨k,rfl⟩ := (mem_iff_exists_enum T j).mp hj
      exact ⟨_, d.join_right S T k⟩

local notation "Mat" => Matrix (Fin n) (Fin n) ℂ

theorem minor_join (M : Mat) (h : ∀ i j, M (d.right i) (d.left j) = 0)
    (S S' : Sub a p) (T T' : Sub b q) :
    minorMat M (d.join S T) (d.join S' T') =
      minorMat (M.submatrix d.left d.left) S S' * minorMat (M.submatrix d.right d.right) T T' := by
  rw [minorMat_apply, minorMat_apply, minorMat_apply,
    ← Matrix.det_reindex_self (finSumFinEquiv (m := p) (n := q)).symm]
  let C := Matrix.of fun i : Fin p => fun j : Fin q => M (d.left (enum S i)) (d.right (enum T' j))
  rw [← Matrix.det_fromBlocks_zero₂₁ _ C]
  congr 1
  ext (i|i) (j|j) <;> simp [Matrix.reindex_apply, join_left, join_right, C, h]

private theorem extract {m r : ℕ} (e : Fin m ↪o Fin n) (f : Fin r → Fin n)
    (hf : Function.Injective f) (hr : ∀ i, ∃ j, e j = f i) :
    ∃ S : Sub m r, ∀ i, ∃ j ∈ S.val, e j = f i := by
  choose g hg using hr
  have hinj : Function.Injective g := fun i j h => hf (by rw [← hg, ← hg, h])
  refine ⟨⟨Finset.univ.image g, by change (Finset.univ.image g).card = r; rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]⟩,
    fun i => ⟨g i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, hg i⟩⟩

/-- Nonzero minors with a joined column have joined rows if columns in each
block are supported on the same block. -/
theorem support (M : Mat)
    (hl : ∀ i j, M i (d.left j) ≠ 0 → ∃ k, d.left k = i)
    (hr : ∀ i j, M i (d.right j) ≠ 0 → ∃ k, d.right k = i)
    (U : Sub n (p+q)) (S : Sub a p) (T : Sub b q) (h : minorMat M U (d.join S T) ≠ 0) :
    ∃ S' : Sub a p, ∃ T' : Sub b q, d.join S' T' = U := by
  rw [minorMat_apply, Matrix.det_apply] at h
  obtain ⟨σ, _, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have hM (i) : M (enum U (σ i)) (enum (d.join S T) i) ≠ 0 := by
    intro hi
    apply hσ
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by exact hi), smul_zero]
  obtain ⟨S', hs⟩ := extract d.left (fun i : Fin p => enum U (σ (Fin.castAdd q i)))
    (fun _ _ h => by simpa using σ.injective ((enum U).injective h))
    (fun i => hl _ (enum S i) (by rw [← d.join_left S T]; apply hM))
  obtain ⟨T', ht⟩ := extract d.right (fun i : Fin q => enum U (σ (Fin.natAdd p i)))
    (fun _ _ h => by simpa using σ.injective ((enum U).injective h))
    (fun i => hr _ (enum T i) (by rw [← d.join_right S T]; apply hM))
  refine ⟨S', T', Eq.symm (Subtype.ext (Finset.eq_of_subset_of_card_le ?_ ?_))⟩
  · intro x hx
    obtain ⟨i, rfl⟩ := (mem_iff_exists_enum U x).mp hx
    obtain ⟨j, rfl⟩ := σ.surjective i
    rw [mem_join]
    induction j using Fin.addCases
    · exact Or.inl (hs _)
    · exact Or.inr (ht _)
  · rw [U.property, (d.join S' T').property]

/-- The submatrix on joined indices is the tensor of the two matrices of minors,
and all remaining rows of these columns vanish. -/
def RealTranslationBlockMinorsStatement (M : Mat) (p q : ℕ) : Prop :=
  (∀ i j, M i (d.left j) ≠ 0 → ∃ k, d.left k = i) →
  (∀ i j, M i (d.right j) ≠ 0 → ∃ k, d.right k = i) →
  ∀ (S : Sub a p) (T : Sub b q),
    (∀ S' T', minorMat M (d.join S' T') (d.join S T) =
      minorMat (M.submatrix d.left d.left) S' S * minorMat (M.submatrix d.right d.right) T' T) ∧
    (∀ U, minorMat M U (d.join S T) ≠ 0 → ∃ S' : Sub a p, ∃ T' : Sub b q, d.join S' T' = U)

theorem realTranslationBlockMinors (M : Mat) (p q : ℕ) :
    RealTranslationBlockMinorsStatement d M p q := by
  intro hl hr S T
  refine ⟨fun S' T' => d.minor_join M ?_ S' S T' T, fun U => d.support M hl hr U S T⟩
  intro i j
  by_contra h
  obtain ⟨k, hk⟩ := hl _ _ h
  exact (d.sep k i).ne hk

#check RealTranslationBlockMinorsStatement
end TranslationSplit
end Langlands.NormalizedIntertwining.Archimedean
