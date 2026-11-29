import Langlands.Representation.CuspidalSupport.LeviSplitContraction
import Langlands.Covering.KazhdanPatterson.CrossBlockCommutator
import Langlands.Covering.KazhdanPatterson.DeterminantInsertion
import Langlands.Covering.KazhdanPatterson.IntervalPermutations

/-! # The coordinate intervals of a standard Levi -/

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)

variable {s : ℕ} (B : BlockShape s)

/-- The number of coordinates in the blocks preceding block `i`. -/
def leviBlockOffset (i : Fin B.length) : ℕ :=
  ∑ j : Fin i.val, B.size (Fin.castLE i.isLt.le j)

theorem leviBlockOffset_add_size_le (i : Fin B.length) : leviBlockOffset B i + B.size i ≤ s := by
  have hp := B.positive i
  let j : Fin (B.size i) := ⟨B.size i - 1, by omega⟩
  have hj := (B.index i j).isLt
  rw [Langlands.CuspidalSupport.LeviAdmissibility.index_val] at hj
  dsimp [j] at hj
  unfold leviBlockOffset
  omega

/-- The Library's block numbering is insertion on a consecutive interval. -/
theorem leviBlockIndex_eq_interval (i : Fin B.length) :
    B.index i = intervalCoordinateEmbedding (leviBlockOffset B i) (leviBlockOffset_add_size_le B i) := by
  apply Function.Embedding.ext
  intro j
  exact Fin.ext (Langlands.CuspidalSupport.LeviAdmissibility.index_val B i j)

variable {F : Type*} [Field F]

/-- The single-block Levi embedding is the matrix insertion with identity complement. -/
theorem ambientBlock_eq_glCoordinateEmbedding (i : Fin B.length) :
    ambientBlock (F := F) B i = glCoordinateEmbedding (B.index i) := by
  apply MonoidHom.ext
  intro g
  apply Units.ext
  apply Matrix.ext
  intro k l
  obtain ⟨⟨b, k⟩, rfl⟩ := B.indexEquiv.surjective k
  obtain ⟨⟨d, l⟩, rfl⟩ := B.indexEquiv.surjective l
  change B.leviEmbedding F (leviBlockInclusion B i g) (B.index b k) (B.index d l) =
    coordinateMatrixEmbedding (B.index i) g.val (B.index b k) (B.index d l)
  have hout {b : Fin B.length} (hb : b ≠ i) (k : Fin (B.size b)) : B.index b k ∉ Set.range (B.index i) := by
    rintro ⟨k', hk'⟩
    exact hb (congrArg Sigma.fst (B.indexEquiv.injective hk')).symm
  by_cases hbd : b = d
  · subst d
    rw [B.leviEmbedding_apply_same]
    by_cases hbi : b = i
    · subst b
      rw [coordinateMatrixEmbedding_apply_inside]
      change (Pi.mulSingle i g : B.Levi F) i k l = _
      rw [Pi.mulSingle_eq_same]
    · rw [coordinateMatrixEmbedding_apply_outside _ _ _ _ (Or.inl (hout hbi k))]
      change (Pi.mulSingle i g : B.Levi F) b k l = _
      rw [Pi.mulSingle_eq_of_ne hbi]
      change (1 : Matrix (Fin (B.size b)) (Fin (B.size b)) F) k l = _
      simp only [Matrix.one_apply, (B.index b).injective.eq_iff]
  · rw [B.leviEmbedding_apply_ne F _ _ _ hbd]
    have hne : B.index b k ≠ B.index d l := fun he => hbd (congrArg Sigma.fst (B.indexEquiv.injective he))
    have ho : B.index b k ∉ Set.range (B.index i) ∨ B.index d l ∉ Set.range (B.index i) := by
      by_cases hbi : b = i
      · subst b
        exact Or.inr (hout (Ne.symm hbd) l)
      · exact Or.inl (hout hbi k)
    rw [coordinateMatrixEmbedding_apply_outside _ _ _ _ ho, Matrix.one_apply_ne hne]

/-- The actual Levi block is the consecutive coordinate insertion for its prefix offset. -/
theorem ambientBlock_eq_interval (i : Fin B.length) :
    ambientBlock (F := F) B i =
      glCoordinateEmbedding (intervalCoordinateEmbedding (leviBlockOffset B i) (leviBlockOffset_add_size_le B i)) := by
  rw [ambientBlock_eq_glCoordinateEmbedding, leviBlockIndex_eq_interval]

end Langlands.KazhdanPatterson
