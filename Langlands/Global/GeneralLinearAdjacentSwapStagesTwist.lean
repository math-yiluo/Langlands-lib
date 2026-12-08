import Langlands.Global.GeneralLinearAdjacentSwapStages
import Langlands.Global.Factors.CuspidalPairTwistedSections
import Langlands.Global.GeneralLinearStandardFamilyCompact
import Langlands.Global.GeneralLinearResidualBlockSwapMatrixIntegral
import Langlands.Global.AdelicParameterTwistAutomorphyReduction

/-! # Induction in stages for an adjacent block swap: twists and intertwining integrals

For a block shape `B` of `GL_N` and adjacent blocks `j`, `j + 1` of sizes `a` and `b`, the
embedding `ι` of `GL_{a+b}` as the merged block carries the standard compact subgroup into the
standard compact subgroup and the two-block parabolic of sizes `(a, b)` into the parabolic of `B`.
Hence, for a parameter given by complex exponents `s_i` of the block determinants, the
`B`-twisted function `φ_λ` restricted along `ι` is the twist of `φ ∘ ι` for the two-block
parabolic of `GL_{a+b}` with exponents `(s_j, s_{j+1})`. At a point `k` of the standard compact
subgroup, the intertwining integral of the adjacent swap is therefore the two-block intertwining
integral at `1` of `y ↦ φ(ι(y) k)` on `GL_{a+b}`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MeasureTheory NumberField
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.GeneralLinearIntertwiningLevi

open Langlands.GeneralLinear (BlockShape)
open Langlands.GroupScheme Langlands.GroupScheme.GeneralLinear
open Langlands.Automorphic (blockShapeSingleEmbedding)

section Entries

variable {n : ℕ} (D : BlockShape n) (m : Fin D.length) (A : Type*) [CommRing A]

/-- Inside the embedded block, the single-block embedding has the entries of the block matrix. -/
theorem blockShapeSingleEmbedding_apply_same (X : Langlands.GeneralLinear (D.size m) A)
    (α β : Fin (D.size m)) :
    blockShapeSingleEmbedding D A m X (D.index m α) (D.index m β) = X α β := by
  change D.leviEmbedding A (Pi.mulSingle m X) (D.index m α) (D.index m β) = _
  rw [Langlands.GeneralLinear.BlockShape.leviEmbedding_apply_same, Pi.mulSingle_eq_same]

/-- If the row or the column lies outside the embedded block, the single-block embedding has the
entry of the identity matrix. -/
theorem blockShapeSingleEmbedding_apply_of_not_mem (X : Langlands.GeneralLinear (D.size m) A)
    (k l : Fin n) (hkl : (∀ z, k ≠ D.index m z) ∨ (∀ z, l ≠ D.index m z)) :
    blockShapeSingleEmbedding D A m X k l = (1 : Matrix (Fin n) (Fin n) A) k l := by
  obtain ⟨p, x, rfl⟩ := exists_eq_index D k
  obtain ⟨q, y, rfl⟩ := exists_eq_index D l
  change D.leviEmbedding A (Pi.mulSingle m X) (D.index p x) (D.index q y) = _
  by_cases hpq : p = q
  · subst hpq
    have hpm : p ≠ m := by
      rintro rfl
      rcases hkl with hk | hl
      · exact hk x rfl
      · exact hl y rfl
    rw [Langlands.GeneralLinear.BlockShape.leviEmbedding_apply_same, Pi.mulSingle_eq_of_ne hpm]
    change (1 : Matrix (Fin (D.size p)) (Fin (D.size p)) A) x y = _
    rw [Matrix.one_apply, Matrix.one_apply]
    exact if_congr (D.index p).injective.eq_iff.symm rfl rfl
  · rw [D.leviEmbedding_apply_ne A _ x y hpq, Matrix.one_apply]
    symm
    rw [ite_eq_right_iff]
    intro heq
    exact absurd (Sigma.mk.inj_iff.mp (D.indexEquiv.injective heq)).1 hpq

end Entries

section Shapes

variable {N : ℕ}

private theorem index_val_eq (X : BlockShape N) (i : Fin X.length) (x : Fin (X.size i)) :
    (X.index i x).val = (∑ k : Fin i.val, X.size (Fin.castLE i.isLt.le k)) + x.val := by
  change (Fin.cast X.sum_eq (finSigmaFinEquiv ⟨i, x⟩)).val = _
  rw [Fin.val_cast, finSigmaFinEquiv_apply]

/-- The number of coordinates in the blocks before block `i`. -/
private def offset (X : BlockShape N) (i : Fin X.length) : ℕ :=
  ∑ k : Fin i.val, X.size (Fin.castLE i.isLt.le k)

private theorem index_val_eq_offset (X : BlockShape N) (i : Fin X.length) (x : Fin (X.size i)) :
    (X.index i x).val = offset X i + x.val :=
  index_val_eq X i x

private theorem offset_succ (X : BlockShape N) (j : ℕ) (h : j + 1 < X.length) :
    offset X ⟨j + 1, h⟩ = offset X ⟨j, by omega⟩ + X.size ⟨j, by omega⟩ := by
  unfold offset
  rw [Fin.sum_univ_castSucc]
  rfl

private theorem offset_add_size_le (X : BlockShape N) {i i' : Fin X.length} (hii : i < i') :
    offset X i + X.size i ≤ offset X i' := by
  have h1 := X.positive i
  have h2 := X.positive i'
  have hlt := X.index_lt_index_of_block_lt hii ⟨X.size i - 1, by omega⟩ ⟨0, h2⟩
  rw [Fin.lt_def, index_val_eq_offset, index_val_eq_offset] at hlt
  dsimp only at hlt
  omega

private theorem offset_adjacentMergeIndex (C : BlockShape N) (j : ℕ) (hC : j + 1 < C.length) :
    offset (C.adjacentMerge j hC) (C.adjacentMergeIndex j hC) = offset C ⟨j, by omega⟩ := by
  unfold offset
  refine Finset.sum_congr rfl fun k _ => ?_
  exact C.adjacentMerge_size_of_lt j hC _ k.isLt

variable (B : BlockShape N) (j : ℕ) (h : j + 1 < B.length)

private theorem offset_permute_adjacentSwap_merged :
    offset (B.permute (B.adjacentSwap j h)) ⟨j, Nat.lt_of_succ_lt h⟩ =
      offset B ⟨j, Nat.lt_of_succ_lt h⟩ := by
  unfold offset
  change ∑ k : Fin j, B.size (B.adjacentSwap j h (Fin.castLE _ k)) = _
  refine Finset.sum_congr rfl fun k _ => congrArg B.size ?_
  apply Equiv.swap_apply_of_ne_of_ne
  · intro e
    have := congrArg Fin.val e
    simp only [Fin.val_castLE] at this
    omega
  · intro e
    have := congrArg Fin.val e
    simp only [Fin.val_castLE] at this
    omega

/-- The sizes `a = B.size j` and `b = B.size (j + 1)` add up to the size of the merged block of
the swapped shape. -/
theorem adjacentSwap_source_size_add :
    B.size ⟨j, Nat.lt_of_succ_lt h⟩ + B.size ⟨j + 1, h⟩ =
      ((B.permute (B.adjacentSwap j h)).adjacentMerge j h).size
        ((B.permute (B.adjacentSwap j h)).adjacentMergeIndex j h) := by
  rw [← adjacentSwap_size_add B j h]
  change B.size _ + B.size _ = B.size (B.adjacentSwap j h ⟨j + 1, h⟩) +
    B.size (B.adjacentSwap j h ⟨j, Nat.lt_of_succ_lt h⟩)
  rw [show B.adjacentSwap j h ⟨j + 1, h⟩ = ⟨j, Nat.lt_of_succ_lt h⟩ from
      Equiv.swap_apply_right _ _,
    show B.adjacentSwap j h ⟨j, Nat.lt_of_succ_lt h⟩ = ⟨j + 1, h⟩ from Equiv.swap_apply_left _ _]

/-- **The source two-block shape of an adjacent swap.** The block shape of the merged block of
`(B.permute (B.adjacentSwap j h)).adjacentMerge j h` with the two blocks of sizes
`a = B.size j` and `b = B.size (j + 1)`, in this order. -/
def adjacentSwapSourceShape :
    BlockShape (((B.permute (B.adjacentSwap j h)).adjacentMerge j h).size
      ((B.permute (B.adjacentSwap j h)).adjacentMergeIndex j h)) where
  length := 2
  size := ![B.size ⟨j, Nat.lt_of_succ_lt h⟩, B.size ⟨j + 1, h⟩]
  positive := by
    intro i
    fin_cases i
    · exact B.positive _
    · exact B.positive _
  sum_eq := by
    rw [Fin.sum_univ_two]
    exact adjacentSwap_source_size_add B j h

private theorem sourceShape_index_zero_val (u : Fin (B.size ⟨j, Nat.lt_of_succ_lt h⟩)) :
    ((adjacentSwapSourceShape B j h).index (0 : Fin 2) u).val = u.val := by
  rw [index_val_eq_offset]
  simp [offset]

private theorem sourceShape_index_one_val (v : Fin (B.size ⟨j + 1, h⟩)) :
    ((adjacentSwapSourceShape B j h).index (1 : Fin 2) v).val =
      B.size ⟨j, Nat.lt_of_succ_lt h⟩ + v.val := by
  rw [index_val_eq_offset]
  simp [offset, adjacentSwapSourceShape]

private theorem merged_index_val
    (z : Fin (((B.permute (B.adjacentSwap j h)).adjacentMerge j h).size
      ((B.permute (B.adjacentSwap j h)).adjacentMergeIndex j h))) :
    (((B.permute (B.adjacentSwap j h)).adjacentMerge j h).index
      ((B.permute (B.adjacentSwap j h)).adjacentMergeIndex j h) z).val =
        offset B ⟨j, Nat.lt_of_succ_lt h⟩ + z.val := by
  rw [index_val_eq_offset, offset_adjacentMergeIndex, offset_permute_adjacentSwap_merged]

/-- The coordinates of block `j` of `B` are the coordinates of the first block of the source
two-block shape inside the merged block. -/
theorem index_eq_merged_index_zero (u : Fin (B.size ⟨j, Nat.lt_of_succ_lt h⟩)) :
    B.index ⟨j, Nat.lt_of_succ_lt h⟩ u =
      ((B.permute (B.adjacentSwap j h)).adjacentMerge j h).index
        ((B.permute (B.adjacentSwap j h)).adjacentMergeIndex j h)
        ((adjacentSwapSourceShape B j h).index (0 : Fin 2) u) := by
  apply Fin.ext
  rw [merged_index_val, sourceShape_index_zero_val, index_val_eq_offset]

/-- The coordinates of block `j + 1` of `B` are the coordinates of the second block of the
source two-block shape inside the merged block. -/
theorem index_eq_merged_index_one (v : Fin (B.size ⟨j + 1, h⟩)) :
    B.index ⟨j + 1, h⟩ v =
      ((B.permute (B.adjacentSwap j h)).adjacentMerge j h).index
        ((B.permute (B.adjacentSwap j h)).adjacentMergeIndex j h)
        ((adjacentSwapSourceShape B j h).index (1 : Fin 2) v) := by
  apply Fin.ext
  rw [merged_index_val, sourceShape_index_one_val, index_val_eq_offset, offset_succ B j h]
  omega

/-- The coordinates of the other blocks of `B` lie outside the merged block. -/
theorem index_ne_merged_index (i : Fin B.length) (hi : i.val ≠ j) (hi' : i.val ≠ j + 1)
    (u : Fin (B.size i))
    (z : Fin (((B.permute (B.adjacentSwap j h)).adjacentMerge j h).size
      ((B.permute (B.adjacentSwap j h)).adjacentMergeIndex j h))) :
    B.index i u ≠ ((B.permute (B.adjacentSwap j h)).adjacentMerge j h).index
      ((B.permute (B.adjacentSwap j h)).adjacentMergeIndex j h) z := by
  intro e
  have hv := congrArg Fin.val e
  rw [merged_index_val, index_val_eq_offset] at hv
  have hz := z.isLt
  have hd := adjacentSwap_source_size_add B j h
  have hu := u.isLt
  have hJ1 := offset_succ B j h
  rcases Nat.lt_or_ge i.val j with hij | hij
  · have := offset_add_size_le B (show i < ⟨j, Nat.lt_of_succ_lt h⟩ from hij)
    omega
  · have := offset_add_size_le B (show (⟨j + 1, h⟩ : Fin B.length) < i from
      Fin.lt_def.mpr (by dsimp only; omega))
    omega

/-- **The merged block embedding carries the two-block parabolic into the parabolic of `B`.**
A matrix of the source two-block parabolic of sizes `(B.size j, B.size (j + 1))`, placed in the
merged block, is block upper triangular for `B`. -/
theorem blockShapeSingleEmbedding_mem_parabolic {A : Type*} [CommRing A]
    (X : Langlands.GeneralLinear (((B.permute (B.adjacentSwap j h)).adjacentMerge j h).size
      ((B.permute (B.adjacentSwap j h)).adjacentMergeIndex j h)) A)
    (hX : X ∈ (adjacentSwapSourceShape B j h).parabolic A) :
    blockShapeSingleEmbedding ((B.permute (B.adjacentSwap j h)).adjacentMerge j h) A
      ((B.permute (B.adjacentSwap j h)).adjacentMergeIndex j h) X ∈ B.parabolic A := by
  rw [Langlands.GeneralLinear.BlockShape.mem_parabolic_iff]
  intro i i' a b hii
  by_cases hin : (i.val = j ∨ i.val = j + 1) ∧ (i'.val = j ∨ i'.val = j + 1)
  · have hlt : i'.val < i.val := hii
    obtain ⟨hi, hi'⟩ : i.val = j + 1 ∧ i'.val = j := by
      rcases hin with ⟨hi | hi, hi' | hi'⟩ <;> constructor <;> omega
    obtain rfl : i = ⟨j + 1, h⟩ := Fin.ext hi
    obtain rfl : i' = ⟨j, Nat.lt_of_succ_lt h⟩ := Fin.ext hi'
    rw [index_eq_merged_index_one B j h a, index_eq_merged_index_zero B j h b,
      blockShapeSingleEmbedding_apply_same]
    exact (Langlands.GeneralLinear.BlockShape.mem_parabolic_iff _ _ _).mp hX (1 : Fin 2)
      (0 : Fin 2) a b (Fin.lt_def.mpr Nat.one_pos)
  · rw [blockShapeSingleEmbedding_apply_of_not_mem]
    · exact Matrix.one_apply_ne (B.index_lt_index_of_block_lt hii b a).ne'
    · simp only [not_and_or, not_or] at hin
      rcases hin with hin | hin
      · exact Or.inl fun z => index_ne_merged_index B j h i hin.1 hin.2 a z
      · exact Or.inr fun z => index_ne_merged_index B j h i' hin.1 hin.2 b z

/-- The blocks of `B` other than `j` and `j + 1` of a matrix of the source two-block parabolic,
placed in the merged block, are identity matrices. -/
theorem leviProjection_singleEmbedding_of_ne {A : Type*} [CommRing A]
    (X : Langlands.GeneralLinear (((B.permute (B.adjacentSwap j h)).adjacentMerge j h).size
      ((B.permute (B.adjacentSwap j h)).adjacentMergeIndex j h)) A)
    (hX : X ∈ (adjacentSwapSourceShape B j h).parabolic A)
    (i : Fin B.length) (hi : i.val ≠ j) (hi' : i.val ≠ j + 1) :
    B.leviProjection A ⟨_, blockShapeSingleEmbedding_mem_parabolic B j h X hX⟩ i = 1 := by
  apply Units.ext
  ext a b
  rw [Units.val_one, Matrix.one_apply]
  change blockShapeSingleEmbedding ((B.permute (B.adjacentSwap j h)).adjacentMerge j h) A
    ((B.permute (B.adjacentSwap j h)).adjacentMergeIndex j h) X (B.index i a) (B.index i b) = _
  rw [blockShapeSingleEmbedding_apply_of_not_mem _ _ _ X _ _
    (Or.inl fun z => index_ne_merged_index B j h i hi hi' a z), Matrix.one_apply]
  exact if_congr (B.index i).injective.eq_iff rfl rfl

/-- Block `j` of `B` of a matrix of the source two-block parabolic, placed in the merged block,
is its first diagonal block. -/
theorem leviProjection_singleEmbedding_zero {A : Type*} [CommRing A]
    (X : Langlands.GeneralLinear (((B.permute (B.adjacentSwap j h)).adjacentMerge j h).size
      ((B.permute (B.adjacentSwap j h)).adjacentMergeIndex j h)) A)
    (hX : X ∈ (adjacentSwapSourceShape B j h).parabolic A) :
    B.leviProjection A ⟨_, blockShapeSingleEmbedding_mem_parabolic B j h X hX⟩
        ⟨j, Nat.lt_of_succ_lt h⟩ =
      (adjacentSwapSourceShape B j h).leviProjection A ⟨X, hX⟩ (0 : Fin 2) := by
  apply Units.ext
  ext a b
  change blockShapeSingleEmbedding ((B.permute (B.adjacentSwap j h)).adjacentMerge j h) A
    ((B.permute (B.adjacentSwap j h)).adjacentMergeIndex j h) X
      (B.index ⟨j, Nat.lt_of_succ_lt h⟩ a) (B.index ⟨j, Nat.lt_of_succ_lt h⟩ b) =
    X ((adjacentSwapSourceShape B j h).index (0 : Fin 2) a)
      ((adjacentSwapSourceShape B j h).index (0 : Fin 2) b)
  rw [index_eq_merged_index_zero B j h a, index_eq_merged_index_zero B j h b,
    blockShapeSingleEmbedding_apply_same]

/-- Block `j + 1` of `B` of a matrix of the source two-block parabolic, placed in the merged
block, is its second diagonal block. -/
theorem leviProjection_singleEmbedding_one {A : Type*} [CommRing A]
    (X : Langlands.GeneralLinear (((B.permute (B.adjacentSwap j h)).adjacentMerge j h).size
      ((B.permute (B.adjacentSwap j h)).adjacentMergeIndex j h)) A)
    (hX : X ∈ (adjacentSwapSourceShape B j h).parabolic A) :
    B.leviProjection A ⟨_, blockShapeSingleEmbedding_mem_parabolic B j h X hX⟩ ⟨j + 1, h⟩ =
      (adjacentSwapSourceShape B j h).leviProjection A ⟨X, hX⟩ (1 : Fin 2) := by
  apply Units.ext
  ext a b
  change blockShapeSingleEmbedding ((B.permute (B.adjacentSwap j h)).adjacentMerge j h) A
    ((B.permute (B.adjacentSwap j h)).adjacentMergeIndex j h) X
      (B.index ⟨j + 1, h⟩ a) (B.index ⟨j + 1, h⟩ b) =
    X ((adjacentSwapSourceShape B j h).index (1 : Fin 2) a)
      ((adjacentSwapSourceShape B j h).index (1 : Fin 2) b)
  rw [index_eq_merged_index_one B j h a, index_eq_merged_index_one B j h b,
    blockShapeSingleEmbedding_apply_same]

/-- The two-block weight depends only on the block sizes. -/
theorem twoBlockWeight_congr {a a' b b' n : ℕ} (hab : a + b = n) (hab' : a' + b' = n)
    (ha : a = a') :
    Langlands.GeneralLinear.twoBlockWeight hab = Langlands.GeneralLinear.twoBlockWeight hab' := by
  subst ha
  obtain rfl : b = b' := by omega
  rfl

private theorem blockShapeWeight_adjacentSwapSourceShape
    (k : Fin (((B.permute (B.adjacentSwap j h)).adjacentMerge j h).size
      ((B.permute (B.adjacentSwap j h)).adjacentMergeIndex j h))) :
    blockShapeWeight (adjacentSwapSourceShape B j h) k =
      Langlands.GeneralLinear.twoBlockWeight (adjacentSwap_source_size_add B j h) k - 1 := by
  obtain ⟨p, rfl⟩ :=
    (finSumFinEquiv.trans (finCongr (adjacentSwap_source_size_add B j h))).surjective k
  rcases p with a | b
  · have h0 : (adjacentSwapSourceShape B j h).index (0 : Fin 2) a =
        (finSumFinEquiv.trans (finCongr (adjacentSwap_source_size_add B j h))) (Sum.inl a) := by
      apply Fin.ext
      rw [sourceShape_index_zero_val]
      rfl
    rw [Langlands.GeneralLinear.twoBlockWeight_inl, ← h0, blockShapeWeight_index]
    simp
  · have h1 : (adjacentSwapSourceShape B j h).index (1 : Fin 2) b =
        (finSumFinEquiv.trans (finCongr (adjacentSwap_source_size_add B j h))) (Sum.inr b) := by
      apply Fin.ext
      rw [sourceShape_index_one_val]
      rfl
    rw [Langlands.GeneralLinear.twoBlockWeight_inr, ← h1, blockShapeWeight_index]
    simp
    rfl

/-- The upper two-block unipotent subgroup of `GL_d` with block sizes `(a, b)`, written with the
sizes of the swapped shape, is the unipotent radical of the block parabolic of the source
two-block shape. -/
theorem blockUnipotent_twoBlockWeight_eq_adjacentSwapSourceShape (R : CommRingCat.{u}) :
    blockUnipotent (Fin _) R
        (Langlands.GeneralLinear.twoBlockWeight (adjacentSwap_size_add B j h)) =
      blockUnipotent (Fin _) R (blockShapeWeight (adjacentSwapSourceShape B j h)) := by
  rw [twoBlockWeight_congr (adjacentSwap_size_add B j h) (adjacentSwap_source_size_add B j h) ?_]
  · apply le_antisymm
    · apply blockUnipotent_le_of_le
      intro i i' hle
      rw [blockShapeWeight_adjacentSwapSourceShape, blockShapeWeight_adjacentSwapSourceShape]
        at hle
      omega
    · apply blockUnipotent_le_of_le
      intro i i' hle
      rw [blockShapeWeight_adjacentSwapSourceShape, blockShapeWeight_adjacentSwapSourceShape]
      omega
  · change B.size (B.adjacentSwap j h ⟨j + 1, h⟩) = B.size ⟨j, Nat.lt_of_succ_lt h⟩
    rw [show B.adjacentSwap j h ⟨j + 1, h⟩ = ⟨j, Nat.lt_of_succ_lt h⟩ from
      Equiv.swap_apply_right _ _]

end Shapes

section Compact

variable {F : Type u} [Field F] [NumberField F] {n : ℕ} (D : BlockShape n)

open PrimitiveAdelicHeight IsDedekindDomain
open scoped Matrix

private theorem leviEmbedding_apply_mem {R : Type*} [CommRing R] (S : Set R) (h0 : (0 : R) ∈ S)
    (m : D.Levi R) (hm : ∀ i a b, (m i).val a b ∈ S) (a b : Fin n) :
    (D.leviEmbedding R m).val a b ∈ S := by
  change Matrix.blockDiagonal' (fun i => (m i).val) (D.indexEquiv.symm a)
    (D.indexEquiv.symm b) ∈ S
  rw [Matrix.blockDiagonal'_apply]
  split_ifs with h
  · exact hm _ _ _
  · exact h0

private theorem leviEmbedding_mem_standardIntegral (m : AdelicBlockParabolic.FiniteLevi F D)
    (hm : ∀ i, m i ∈ FiniteAdelicGL.standardIntegral F (D.size i)) :
    D.leviEmbedding (FiniteAdeleRing (𝓞 F) F) m ∈ FiniteAdelicGL.standardIntegral F n := by
  let S : Set (FiniteAdeleRing (𝓞 F) F) :=
    {x | ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 F), x v ∈ v.adicCompletionIntegers F}
  have h0 : (0 : FiniteAdeleRing (𝓞 F) F) ∈ S := fun v => by
    change (0 : v.adicCompletion F) ∈ v.adicCompletionIntegers F
    exact zero_mem _
  apply (FiniteAdelicGL.mem_standardIntegral F n _).mpr
  constructor
  · intro a b v
    exact leviEmbedding_apply_mem D S h0 m
      (fun i c d w => ((FiniteAdelicGL.mem_standardIntegral F _ _).mp (hm i)).1 c d w) a b v
  · intro a b v
    have hinv : (D.leviEmbedding (FiniteAdeleRing (𝓞 F) F) m)⁻¹ =
        D.leviEmbedding (FiniteAdeleRing (𝓞 F) F) m⁻¹ := (map_inv _ m).symm
    rw [hinv]
    exact leviEmbedding_apply_mem D S h0 m⁻¹
      (fun i c d w => ((FiniteAdelicGL.mem_standardIntegral F _ _).mp (hm i)).2 c d w) a b v

private theorem unitary_reindex_blockDiagonal {𝕜 : Type*} [RCLike 𝕜]
    (M : ∀ i : Fin D.length, Matrix (Fin (D.size i)) (Fin (D.size i)) 𝕜)
    (hM : ∀ i, M i ∈ Matrix.unitaryGroup (Fin (D.size i)) 𝕜) :
    Matrix.reindex D.indexEquiv D.indexEquiv (Matrix.blockDiagonal' M) ∈
      Matrix.unitaryGroup (Fin n) 𝕜 := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_reindex,
    Matrix.blockDiagonal'_conjTranspose]
  let e := Matrix.reindexRingEquiv 𝕜 D.indexEquiv
  change e (Matrix.blockDiagonal' M) * e (Matrix.blockDiagonal' fun i => (M i)ᴴ) = 1
  have h : (fun i => M i * (M i)ᴴ) = 1 := funext fun i =>
    (Matrix.mem_unitaryGroup_iff.mp (hM i))
  rw [← map_mul, ← Matrix.blockDiagonal'_mul, h, Matrix.blockDiagonal'_one, map_one]

private theorem mapMatrix_leviEmbedding {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (m : D.Levi R) :
    φ.mapMatrix (D.leviEmbedding R m).val =
      Matrix.reindex D.indexEquiv D.indexEquiv
        (Matrix.blockDiagonal' (fun i => φ.mapMatrix (m i).val)) := by
  change Matrix.reindex D.indexEquiv D.indexEquiv
      ((Matrix.blockDiagonal' fun i => (m i).val).map φ) = _
  rw [Matrix.blockDiagonal'_map _ _ (map_zero φ)]
  rfl

omit [NumberField F] in
private theorem leviEmbedding_mem_standardInfiniteCompact
    (m : AdelicBlockParabolic.InfiniteLevi F D)
    (hm : ∀ i, m i ∈ standardInfiniteCompact F (D.size i)) :
    D.leviEmbedding (InfiniteAdeleRing F) m ∈ standardInfiniteCompact F n := by
  refine (mem_standardInfiniteCompact_iff F n _).mpr ⟨fun v => ?_, fun v => ?_⟩
  · let φ := (realCoord v).comp (InfiniteAdeleRing.ringEquiv_mixedSpace F).toRingHom
    change φ.mapMatrix (D.leviEmbedding (InfiniteAdeleRing F) m).val ∈ _
    rw [mapMatrix_leviEmbedding D φ]
    exact unitary_reindex_blockDiagonal D _ fun i =>
      ((mem_standardInfiniteCompact_iff F (D.size i) (m i)).mp (hm i)).1 v
  · let φ := (complexCoord v).comp (InfiniteAdeleRing.ringEquiv_mixedSpace F).toRingHom
    change φ.mapMatrix (D.leviEmbedding (InfiniteAdeleRing F) m).val ∈ _
    rw [mapMatrix_leviEmbedding D φ]
    exact unitary_reindex_blockDiagonal D _ fun i =>
      ((mem_standardInfiniteCompact_iff F (D.size i) (m i)).mp (hm i)).2 v

private theorem leviEmbedding_mem_standardCompact (m : AdelicBlockParabolic.FullLevi F D)
    (h : ∀ i, m i ∈ standardCompact F (D.size i)) :
    D.leviEmbedding (Adeles F) m ∈ standardCompact F n := by
  apply (mem_standardCompact_iff F n _).mpr
  constructor
  · have hi := congrArg Subtype.val (AdelicBlockParabolic.infinite_leviInParabolic F D m)
    change AdelicGL.infinite F n (D.leviEmbedding (Adeles F) m) =
      D.leviEmbedding (InfiniteAdeleRing F) (AdelicBlockParabolic.leviInfinite F D m) at hi
    rw [hi]
    exact leviEmbedding_mem_standardInfiniteCompact D _ fun i =>
      ((mem_standardCompact_iff F (D.size i) (m i)).mp (h i)).1
  · have hf := congrArg Subtype.val (AdelicBlockParabolic.finite_leviInParabolic F D m)
    change AdelicGL.finite F n (D.leviEmbedding (Adeles F) m) =
      D.leviEmbedding (FiniteAdeleRing (𝓞 F) F) (AdelicBlockParabolic.leviFinite F D m) at hf
    rw [hf]
    exact leviEmbedding_mem_standardIntegral D _ fun i =>
      ((mem_standardCompact_iff F (D.size i) (m i)).mp (h i)).2

/-- The single-block embedding carries the standard compact subgroup of the block into the
standard compact subgroup. -/
theorem blockShapeSingleEmbedding_mem_standardCompact (m : Fin D.length)
    {k : AdelicGL F (D.size m)} (hk : k ∈ standardCompact F (D.size m)) :
    blockShapeSingleEmbedding D (Adeles F) m k ∈ standardCompact F n := by
  apply leviEmbedding_mem_standardCompact
  intro i
  by_cases hi : i = m
  · subst hi
    rw [MonoidHom.mulSingle_apply, Pi.mulSingle_eq_same]
    exact hk
  · rw [MonoidHom.mulSingle_apply, Pi.mulSingle_eq_of_ne hi]
    exact one_mem _

end Compact

section Twist

variable {F : Type u} [Field F] [NumberField F] {N : ℕ}

open AdelicGroupPoints GeneralLinearGroupPoints AdelicBlockEisensteinGeometry
open AdelicBlockScalarSections

private local instance (d : ℕ) : IsAffine (groupScheme (Fin d) (CommRingCat.of F)).X.left :=
  isAffine_groupScheme (Fin d) (CommRingCat.of F)

private local instance (d : ℕ) (R : BlockShape d) :
    IsAffine (blockParabolicScheme (Fin d) (CommRingCat.of F) (blockShapeWeight R)).X.left :=
  blockParabolic_isAffine F R

private local instance (d : ℕ) : Smooth (groupScheme (Fin d) (CommRingCat.of F)).X.hom :=
  smoothStatement (Fin d) (CommRingCat.of F)

private local instance (d : ℕ) :
    LocallyOfFiniteType (groupScheme (Fin d) (CommRingCat.of F)).X.hom :=
  inferInstance

variable (F) in
/-- The embedding of the merged block carries the standard compact subgroup into the standard
compact subgroup. -/
theorem adjacentMergeBlockEmbedding_mem_standardCompactPoints (C : BlockShape N) (j : ℕ)
    (h : j + 1 < C.length)
    {k : AdelicGroupPoints F
      (groupScheme (Fin ((C.adjacentMerge j h).size (C.adjacentMergeIndex j h)))
        (CommRingCat.of F))}
    (hk : k ∈ standardCompactPoints F ((C.adjacentMerge j h).size (C.adjacentMergeIndex j h))) :
    adjacentMergeBlockEmbedding F C j h k ∈ standardCompactPoints F N := by
  change adelicEquiv F N ((adelicEquiv F N).symm
    (blockShapeSingleEmbedding (C.adjacentMerge j h) (Adeles F) (C.adjacentMergeIndex j h)
      (adelicEquiv F _ k))) ∈ PrimitiveAdelicHeight.standardCompact F N
  rw [MulEquiv.apply_symm_apply]
  exact blockShapeSingleEmbedding_mem_standardCompact _ _ hk

variable (B : BlockShape N) (j : ℕ) (h : j + 1 < B.length)

/-- **The block height restricted to the merged block.** For complex exponents `s_i` of the
block determinants of `B`, the height power of `B` at `ι(y)`, `ι` the embedding of the merged
block of the adjacent swap at `j`, is the height power of the source two-block shape at `y` with
exponents `(s_j, s_{j+1})`. -/
theorem heightPower_adjacentMergeBlockEmbedding (s : Fin B.length → ℂ)
    (y : AdelicGroupPoints F (groupScheme
      (Fin (((B.permute (B.adjacentSwap j h)).adjacentMerge j h).size
        ((B.permute (B.adjacentSwap j h)).adjacentMergeIndex j h))) (CommRingCat.of F))) :
    (isIwasawaCompact_blockParabolic F B).heightPower (determinantParameter F B s)
        (adjacentMergeBlockEmbedding F (B.permute (B.adjacentSwap j h)) j h y) =
      (isIwasawaCompact_blockParabolic F (adjacentSwapSourceShape B j h)).heightPower
        (determinantParameter F (adjacentSwapSourceShape B j h)
          ![s ⟨j, Nat.lt_of_succ_lt h⟩, s ⟨j + 1, h⟩]) y := by
  obtain ⟨q₂, k₂, hk₂, rfl⟩ :=
    (isIwasawaCompact_blockParabolic F (adjacentSwapSourceShape B j h)).exists_eq y
  rw [heightPower_determinantParameter F (adjacentSwapSourceShape B j h) _ q₂ hk₂, map_mul]
  have hX₂ := (blockParabolicPointsEquiv F (adjacentSwapSourceShape B j h)
    (CommAlgCat.of F (Adeles F)) q₂).property
  have hmem := blockShapeSingleEmbedding_mem_parabolic B j h _ hX₂
  have hq : map F _ _ (blockParabolicHom (Fin N) (CommRingCat.of F) (blockShapeWeight B))
      ((blockParabolicPointsEquiv F B (CommAlgCat.of F (Adeles F))).symm ⟨_, hmem⟩) =
      adjacentMergeBlockEmbedding F (B.permute (B.adjacentSwap j h)) j h
        (map F _ _ (blockParabolicHom _ (CommRingCat.of F)
          (blockShapeWeight (adjacentSwapSourceShape B j h))) q₂) := by
    apply (adelicEquiv F N).injective
    change (blockParabolicPointsEquiv F B (CommAlgCat.of F (Adeles F))
        ((blockParabolicPointsEquiv F B (CommAlgCat.of F (Adeles F))).symm ⟨_, hmem⟩)).val =
      adelicEquiv F N ((adelicEquiv F N).symm _)
    rw [MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
    rfl
  rw [← hq, heightPower_determinantParameter F B s _
    (adjacentMergeBlockEmbedding_mem_standardCompactPoints F (B.permute (B.adjacentSwap j h)) j h
      hk₂),
    MulEquiv.apply_symm_apply]
  refine congrArg Units.val ?_
  rw [AdelicBlockHeckeCharacter.leviCharacter_apply,
    AdelicBlockHeckeCharacter.leviCharacter_apply,
    Finset.prod_eq_mul (⟨j, Nat.lt_of_succ_lt h⟩ : Fin B.length) ⟨j + 1, h⟩
      (Fin.ne_of_val_ne (Nat.succ_ne_self j).symm)
      (fun c _ hc => by
        rw [leviProjection_singleEmbedding_of_ne B j h _ hX₂ c
          (fun e => hc.1 (Fin.ext e)) (fun e => hc.2 (Fin.ext e)), map_one])
      (fun ha => absurd (Finset.mem_univ _) ha) (fun hb => absurd (Finset.mem_univ _) hb),
    leviProjection_singleEmbedding_zero B j h _ hX₂, leviProjection_singleEmbedding_one B j h _ hX₂]
  symm
  exact Fin.prod_univ_two _

/-- **The parameter twist restricted to the merged block.** For complex exponents `s_i` of the
block determinants of `B`, the `B`-twist of `φ` at `ι(y)`, `ι` the embedding of the merged block
of the adjacent swap at `j`, is the twist of `φ ∘ ι` for the source two-block shape at `y` with
exponents `(s_j, s_{j+1})`. -/
theorem parameterTwist_adjacentMergeBlockEmbedding (φ : AdelicGroupPoints F
      (groupScheme (Fin N) (CommRingCat.of F)) → ℂ) (s : Fin B.length → ℂ)
    (y : AdelicGroupPoints F (groupScheme
      (Fin (((B.permute (B.adjacentSwap j h)).adjacentMerge j h).size
        ((B.permute (B.adjacentSwap j h)).adjacentMergeIndex j h))) (CommRingCat.of F))) :
    (isIwasawaCompact_blockParabolic F B).parameterTwist φ (determinantParameter F B s)
        (adjacentMergeBlockEmbedding F (B.permute (B.adjacentSwap j h)) j h y) =
      (isIwasawaCompact_blockParabolic F (adjacentSwapSourceShape B j h)).parameterTwist
        (φ ∘ adjacentMergeBlockEmbedding F (B.permute (B.adjacentSwap j h)) j h)
        (determinantParameter F (adjacentSwapSourceShape B j h)
          ![s ⟨j, Nat.lt_of_succ_lt h⟩, s ⟨j + 1, h⟩]) y := by
  change φ _ * _ = φ _ * _
  rw [heightPower_adjacentMergeBlockEmbedding]

private local instance (d : ℕ) (w : Fin d → ℤ) :
    IsClosedImmersion (blockParabolicHom (Fin d) (CommRingCat.of F) w).hom.hom.left :=
  isClosedSubgroup_blockParabolicHom (Fin d) (CommRingCat.of F) w

private local instance (d : ℕ) (w : Fin d → ℤ) :
    IsClosedImmersion (blockUnipotentHom (Fin d) (CommRingCat.of F) w).hom.hom.left :=
  isClosedSubgroup_blockUnipotentHom (Fin d) (CommRingCat.of F) w

private local instance (d : ℕ) (w : Fin d → ℤ) :
    IsAffine (blockUnipotentScheme (Fin d) (CommRingCat.of F) w).X.left :=
  let : IsAffineHom (blockUnipotentScheme (Fin d) (CommRingCat.of F) w).X.hom :=
    (isClosedSubgroup_blockUnipotentHom (Fin d) (CommRingCat.of F) w).isAffineHom
  isAffine_of_isAffineHom (blockUnipotentScheme (Fin d) (CommRingCat.of F) w).X.hom

omit [NumberField F] in
/-- The scheme inclusion of the unipotent radical of the block parabolic of the source two-block
shape has the upper two-block unipotent subgroup with block sizes `(a, b)` as its image. -/
theorem range_blockUnipotentInclusion_adjacentSwapSourceShape :
    SubgroupFunctor.range
      (AdelicBlockEisensteinGeometry.blockUnipotentInclusion F (adjacentSwapSourceShape B j h) ≫
        blockParabolicHom (Fin _) (CommRingCat.of F)
          (blockShapeWeight (adjacentSwapSourceShape B j h))) =
      blockUnipotent (Fin _) (CommRingCat.of F)
        (Langlands.GeneralLinear.twoBlockWeight (adjacentSwap_size_add B j h)) := by
  rw [AdelicBlockEisensteinGeometry.blockUnipotentInclusion_comp,
    (isRepresentedBy_blockUnipotent (n := Fin _) (R := CommRingCat.of F)
      (e := blockShapeWeight (adjacentSwapSourceShape B j h))).2,
    blockUnipotent_twoBlockWeight_eq_adjacentSwapSourceShape]

private local instance (r s : ℕ) : MeasurableSpace (Matrix (Fin r) (Fin s) (Adeles F)) := borel _

private local instance (r s : ℕ) : BorelSpace (Matrix (Fin r) (Fin s) (Adeles F)) := ⟨rfl⟩

open Langlands.Automorphic.GroupSchemeFunctions GeneralLinearBlockSemidirect in
/-- **Induction in stages for an adjacent block swap.** Take the hypotheses of
`intertwiningIntegral_adjacentSwap_eq_blockSwap` with the parameter `determinantParameter F B s`.
At a point `k` of the standard compact subgroup, the intertwining integral of the adjacent swap
at `j` equals the two-block intertwining integral at `1` on `GL_d`, for the block parabolic of
the source two-block shape and the two-block swap, of the function `y ↦ φ(ι(y) k)` with the
exponents `(s_j, s_{j+1})`. -/
theorem intertwiningIntegral_adjacentSwap_eq_twoBlock
    {U V : GroupScheme (Spec (CommRingCat.of F))}
    (iU : U ⟶ blockParabolicScheme (Fin N) (CommRingCat.of F) (blockShapeWeight B))
    (jV : V ⟶ groupScheme (Fin N) (CommRingCat.of F))
    [IsAffine V.X.left] [IsClosedImmersion jV.hom.hom.left]
    (hU : SubgroupFunctor.range
        (iU ≫ blockParabolicHom (Fin N) (CommRingCat.of F) (blockShapeWeight B)) =
      blockUnipotent (Fin N) (CommRingCat.of F) (blockShapeWeight B))
    (hV : SubgroupFunctor.range jV =
      blockUnipotent (Fin N) (CommRingCat.of F)
        (blockShapeWeight (B.permute (B.adjacentSwap j h))))
    (hUu : IsUnipotent U)
    {φ : AdelicGroupPoints F (groupScheme (Fin N) (CommRingCat.of F)) → ℂ}
    (hφ : IsLeftInvariantUnder F (groupScheme (Fin N) (CommRingCat.of F))
      (parabolicUnipotentImage F
        (blockParabolicHom (Fin N) (CommRingCat.of F) (blockShapeWeight B)) iU) φ)
    (hφc : Continuous φ) (s : Fin B.length → ℂ)
    {k : AdelicGroupPoints F (groupScheme (Fin N) (CommRingCat.of F))}
    (hk : k ∈ standardCompactPoints F N) :
    (isIwasawaCompact_blockParabolic F B).intertwiningIntegral iU jV
        (permPoint (CommRingCat.of F) (B.blockPermutation (B.adjacentSwap j h))) φ
        (determinantParameter F B s) k =
      (isIwasawaCompact_blockParabolic F (adjacentSwapSourceShape B j h)).intertwiningIntegral
        (AdelicBlockEisensteinGeometry.blockUnipotentInclusion F (adjacentSwapSourceShape B j h))
        (blockUnipotentHom (Fin _) (CommRingCat.of F)
          (Langlands.GeneralLinear.twoBlockWeight
            (adjacentMerge_size_eq (B.permute (B.adjacentSwap j h)) j h)))
        (GeneralLinearResidual.blockSwapPoint (F := F) (adjacentSwap_size_add B j h))
        (fun y => φ (adjacentMergeBlockEmbedding F (B.permute (B.adjacentSwap j h)) j h y * k))
        (determinantParameter F (adjacentSwapSourceShape B j h)
          ![s ⟨j, Nat.lt_of_succ_lt h⟩, s ⟨j + 1, h⟩]) 1 := by
  rw [intertwiningIntegral_adjacentSwap_eq_blockSwap B j h iU jV hU hV hUu hφ hφc _ k,
    GeneralLinearResidual.intertwiningIntegral_blockSwap_matrix (adjacentSwap_size_add B j h)
      _ _ _ (adjacentMerge_size_eq (B.permute (B.adjacentSwap j h)) j h)
      (range_blockUnipotentInclusion_adjacentSwapSourceShape B j h)
      (isRepresentedBy_blockUnipotent (n := Fin _) (R := CommRingCat.of F)
        (e := Langlands.GeneralLinear.twoBlockWeight
          (adjacentMerge_size_eq (B.permute (B.adjacentSwap j h)) j h))).2]
  refine integral_congr_ae (Filter.Eventually.of_forall fun X => ?_)
  simp only [GeneralLinearResidual.blockSwapMatrixIntegrand, IsIwasawaCompact.parameterTwist,
    mul_one]
  rw [IsIwasawaCompact.heightPower_mul_right _ _ _ hk, heightPower_adjacentMergeBlockEmbedding]

end Twist

end Langlands.Global.GeneralLinearIntertwiningLevi
