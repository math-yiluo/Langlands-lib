import Langlands.Global.GeneralLinearResidualBlockSwapScheme
import Langlands.Global.GeneralLinearAdjacentMergeLeviCoordinates
import Langlands.Global.GeneralLinearResidualBlockSwapIntegral
import Langlands.GroupScheme.Reductive.GeneralLinearMaximal

/-! # The adjacent block swap of `GL_N` as a two-block swap in one block

For a block shape `B` of `GL_N`, the permutation of the coordinates exchanging the adjacent
blocks `j` and `j + 1` (of sizes `a` and `b`) acts only inside the merged block of size `a + b`,
where it is the permutation of the two-block swap of `GL_{a+b}`. Consequently the elementary
intertwining integral of the adjacent swap is the two-block swap integral for the function
`y ↦ φ_λ(ι(y) g)` of `y ∈ GL_{b+a}(𝔸)`, with `ι` the embedding of the merged block.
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
open Langlands.Automorphic (blockShapeSingleEmbedding blockSwap blockEquiv blockSwap_inv_apply)

section Permutation

variable {n : ℕ} (D : BlockShape n) (i : Fin D.length)

/-- The permutation of `Fin n` acting by `σ` on the positions inside block `i` of `D` and
fixing every coordinate of the other blocks. -/
def singleBlockPerm (σ : Equiv.Perm (Fin (D.size i))) : Equiv.Perm (Fin n) :=
  D.indexEquiv.symm.trans ((Equiv.sigmaCongrRight
    (Pi.mulSingle (M := fun k => Equiv.Perm (Fin (D.size k))) i σ)).trans D.indexEquiv)

theorem singleBlockPerm_index (σ : Equiv.Perm (Fin (D.size i))) (k : Fin D.length)
    (x : Fin (D.size k)) :
    singleBlockPerm D i σ (D.index k x) =
      D.index k (Pi.mulSingle (M := fun k => Equiv.Perm (Fin (D.size k))) i σ k x) := by
  change D.indexEquiv (Equiv.sigmaCongrRight _ (D.indexEquiv.symm (D.indexEquiv ⟨k, x⟩))) = _
  rw [Equiv.symm_apply_apply]
  rfl

theorem singleBlockPerm_index_same (σ : Equiv.Perm (Fin (D.size i))) (x : Fin (D.size i)) :
    singleBlockPerm D i σ (D.index i x) = D.index i (σ x) := by
  rw [singleBlockPerm_index, Pi.mulSingle_eq_same]

theorem singleBlockPerm_index_of_ne (σ : Equiv.Perm (Fin (D.size i))) {k : Fin D.length}
    (hk : k ≠ i) (x : Fin (D.size k)) :
    singleBlockPerm D i σ (D.index k x) = D.index k x := by
  rw [singleBlockPerm_index, Pi.mulSingle_eq_of_ne hk]
  rfl

/-- The permutation matrix of a single-block permutation is the permutation matrix of the block
permutation, embedded in that block. -/
theorem permGL_singleBlockPerm (A : Type*) [CommRing A] (σ : Equiv.Perm (Fin (D.size i))) :
    permGL A (singleBlockPerm D i σ) = blockShapeSingleEmbedding D A i (permGL A σ) := by
  apply Matrix.GeneralLinearGroup.ext
  intro k l
  obtain ⟨p, x, rfl⟩ := exists_eq_index D k
  obtain ⟨q, y, rfl⟩ := exists_eq_index D l
  change (if D.index p x = singleBlockPerm D i σ (D.index q y) then (1 : A) else 0) =
    D.leviEmbedding A (Pi.mulSingle i (permGL A σ)) (D.index p x) (D.index q y)
  by_cases hpq : p = q
  · subst hpq
    rw [Langlands.GeneralLinear.BlockShape.leviEmbedding_apply_same]
    by_cases hpi : p = i
    · subst hpi
      rw [singleBlockPerm_index_same, Pi.mulSingle_eq_same]
      change _ = (if x = σ y then (1 : A) else 0)
      exact if_congr (D.index p).injective.eq_iff rfl rfl
    · rw [singleBlockPerm_index_of_ne D i σ hpi, Pi.mulSingle_eq_of_ne hpi]
      change _ = (1 : Matrix (Fin (D.size p)) (Fin (D.size p)) A) x y
      rw [Matrix.one_apply]
      exact if_congr (D.index p).injective.eq_iff rfl rfl
  · rw [D.leviEmbedding_apply_ne A _ x y hpq, singleBlockPerm_index]
    rw [ite_eq_right_iff]
    intro heq
    exact absurd (Sigma.mk.inj_iff.mp (D.indexEquiv.injective heq)).1 hpq

end Permutation

section AdjacentSwap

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

/-- The blocks before the merged block of the adjacent merge have the same total size as the
blocks before block `j`. -/
private theorem offset_adjacentMergeIndex (C : BlockShape N) (j : ℕ) (hC : j + 1 < C.length) :
    offset (C.adjacentMerge j hC) (C.adjacentMergeIndex j hC) = offset C ⟨j, by omega⟩ := by
  unfold offset
  refine Finset.sum_congr rfl fun k _ => ?_
  exact C.adjacentMerge_size_of_lt j hC _ k.isLt

variable (B : BlockShape N) (j : ℕ) (h : j + 1 < B.length)

/-- The merged block of the swapped shape has size `a + b`, where `a` and `b` are the sizes of the
blocks `j + 1` and `j` of the swapped shape, that is, of the blocks `j` and `j + 1` of `B`. -/
theorem adjacentSwap_size_add :
    (B.permute (B.adjacentSwap j h)).size ⟨j + 1, h⟩ +
        (B.permute (B.adjacentSwap j h)).size ⟨j, Nat.lt_of_succ_lt h⟩ =
      ((B.permute (B.adjacentSwap j h)).adjacentMerge j h).size
        ((B.permute (B.adjacentSwap j h)).adjacentMergeIndex j h) := by
  rw [Nat.add_comm]
  exact adjacentMerge_size_eq (B.permute (B.adjacentSwap j h)) j h

private theorem adjacentSwap_apply_of_ne (c : Fin B.length) (h1 : c.val ≠ j)
    (h2 : c.val ≠ j + 1) : B.adjacentSwap j h c = c :=
  Equiv.swap_apply_of_ne_of_ne (fun e => h1 (congrArg Fin.val e))
    (fun e => h2 (congrArg Fin.val e))

/-- Away from block `j + 1`, the blocks before a block of the swapped shape have the same total
size as in `B`. -/
private theorem offset_permute_adjacentSwap (c : Fin B.length) (hc : c.val ≠ j + 1) :
    offset (B.permute (B.adjacentSwap j h)) c = offset B c := by
  unfold offset
  change ∑ k : Fin c.val, B.size (B.adjacentSwap j h (Fin.castLE c.isLt.le k)) = _
  rcases Nat.lt_or_ge j c.val with hjc | hjc
  · have hjc' : j + 1 < c.val := by omega
    let s' : Equiv.Perm (Fin c.val) := Equiv.swap ⟨j, by omega⟩ ⟨j + 1, hjc'⟩
    have hcomm : ∀ k : Fin c.val,
        B.adjacentSwap j h (Fin.castLE c.isLt.le k) = Fin.castLE c.isLt.le (s' k) := fun k => by
      rw [(Fin.castLE_injective c.isLt.le).map_swap]
      rfl
    simp_rw [hcomm]
    exact Equiv.sum_comp s' (fun k => B.size (Fin.castLE c.isLt.le k))
  · refine Finset.sum_congr rfl fun k _ => congrArg B.size ?_
    apply adjacentSwap_apply_of_ne
    · have := k.isLt
      simp only [Fin.val_castLE]
      omega
    · have := k.isLt
      simp only [Fin.val_castLE]
      omega

/-- The values of the inverse two-block swap: position `z < a` goes to `z + b`, and position
`z ≥ a` goes to `z - a`. -/
private theorem blockSwap_inv_val {a b d : ℕ} (hab : a + b = d) (z : Fin d) :
    ((blockSwap hab)⁻¹ z).val = if z.val < a then z.val + b else z.val - a := by
  obtain ⟨p, rfl⟩ := (blockEquiv hab).surjective z
  rw [blockSwap_inv_apply]
  rcases p with x | y
  · have := x.isLt
    simp [blockEquiv, this]
    omega
  · simp [blockEquiv]

set_option maxHeartbeats 1600000 in
/-- **The permutation of an adjacent block swap acts in the merged block only.** The coordinate
permutation moving the blocks of `B` onto those of `B.permute (B.adjacentSwap j h)` fixes every
coordinate outside the merged block of `(B.permute (B.adjacentSwap j h)).adjacentMerge j h` and
acts inside it as the inverse two-block swap, sending the blocks of sizes `(a, b)` to the blocks
of sizes `(b, a)`. -/
theorem blockPermutation_adjacentSwap :
    B.blockPermutation (B.adjacentSwap j h) =
      singleBlockPerm ((B.permute (B.adjacentSwap j h)).adjacentMerge j h)
        ((B.permute (B.adjacentSwap j h)).adjacentMergeIndex j h)
        (blockSwap (adjacentSwap_size_add B j h))⁻¹ := by
  have hj : j < B.length := by omega
  let J : Fin B.length := ⟨j, hj⟩
  let J1 : Fin B.length := ⟨j + 1, h⟩
  have hsJ : B.adjacentSwap j h J = J1 := Equiv.swap_apply_left _ _
  have hsJ1 : B.adjacentSwap j h J1 = J := Equiv.swap_apply_right _ _
  -- the sizes and offsets of `B`
  obtain ⟨o, ho⟩ : ∃ o, offset B J = o := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, B.size J = a := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, B.size J1 = b := ⟨_, rfl⟩
  have hoJ1 : offset B J1 = o + a := by
    rw [← ho, ← ha]
    exact offset_succ B j h
  have hpa := B.positive J
  have hpb := B.positive J1
  -- the swapped shape
  have hCoff : ∀ c : Fin B.length, c.val ≠ j + 1 →
      offset (B.permute (B.adjacentSwap j h)) c = offset B c :=
    offset_permute_adjacentSwap B j h
  have hCJ : offset (B.permute (B.adjacentSwap j h)) J = o := by
    rw [hCoff J (by simp [J])]
    exact ho
  have hCsJ : (B.permute (B.adjacentSwap j h)).size J = b := by
    change B.size (B.adjacentSwap j h J) = b
    rw [hsJ, hb]
  have hCsJ1 : (B.permute (B.adjacentSwap j h)).size J1 = a := by
    change B.size (B.adjacentSwap j h J1) = a
    rw [hsJ1, ha]
  have hCJ1 : offset (B.permute (B.adjacentSwap j h)) J1 = o + b := by
    rw [offset_succ (B.permute (B.adjacentSwap j h)) j h]
    change offset (B.permute (B.adjacentSwap j h)) J +
      (B.permute (B.adjacentSwap j h)).size J = _
    rw [hCJ, hCsJ]
  -- the merged shape
  have hDm : offset ((B.permute (B.adjacentSwap j h)).adjacentMerge j h) ((B.permute (B.adjacentSwap j h)).adjacentMergeIndex j h) = o :=
    (offset_adjacentMergeIndex (B.permute (B.adjacentSwap j h)) j h).trans hCJ
  have hDsize : ((B.permute (B.adjacentSwap j h)).adjacentMerge j h).size ((B.permute (B.adjacentSwap j h)).adjacentMergeIndex j h) = b + a := by
    rw [← adjacentMerge_size_eq (B.permute (B.adjacentSwap j h)) j h]
    change (B.permute (B.adjacentSwap j h)).size J + (B.permute (B.adjacentSwap j h)).size J1 = b + a
    rw [hCsJ, hCsJ1]
  have hDlt : ∀ i' : Fin ((B.permute (B.adjacentSwap j h)).adjacentMerge j h).length, i'.val < j →
      offset ((B.permute (B.adjacentSwap j h)).adjacentMerge j h) i' + ((B.permute (B.adjacentSwap j h)).adjacentMerge j h).size i' ≤ o := fun i' hi' => by
    rw [← hDm]
    exact offset_add_size_le _ (show i' < (B.permute (B.adjacentSwap j h)).adjacentMergeIndex j h from hi')
  have hDgt : ∀ i' : Fin ((B.permute (B.adjacentSwap j h)).adjacentMerge j h).length, j < i'.val →
      o + (b + a) ≤ offset ((B.permute (B.adjacentSwap j h)).adjacentMerge j h) i' := fun i' hi' => by
    rw [← hDm, ← hDsize]
    exact offset_add_size_le _ (show (B.permute (B.adjacentSwap j h)).adjacentMergeIndex j h < i' from hi')
  have hσ := blockSwap_inv_val (adjacentSwap_size_add B j h)
  -- comparison on all coordinates
  apply Equiv.ext
  intro k
  obtain ⟨i, x, hix⟩ := exists_eq_index (B.permute (B.adjacentSwap j h)) (B.blockPermutation (B.adjacentSwap j h) k)
  have hk : B.index (B.adjacentSwap j h i) x = k := by
    rw [← B.blockPermutation_symm_index (B.adjacentSwap j h) i x]
    rw [hix, Equiv.symm_apply_apply]
  obtain ⟨i', z, rfl⟩ := exists_eq_index ((B.permute (B.adjacentSwap j h)).adjacentMerge j h) k
  rw [← hix]
  apply Fin.ext
  have hkv := congrArg Fin.val hk
  rw [index_val_eq_offset, index_val_eq_offset] at hkv
  rw [index_val_eq_offset]
  have hx := x.isLt
  have hz := z.isLt
  change x.val < B.size (B.adjacentSwap j h i) at hx
  -- the offset and size of the block `s i` of `B`
  have hBs : (i.val = j ∧ offset B (B.adjacentSwap j h i) = o + a ∧
        B.size (B.adjacentSwap j h i) = b) ∨
      (i.val = j + 1 ∧ offset B (B.adjacentSwap j h i) = o ∧
        B.size (B.adjacentSwap j h i) = a) ∨
      (i.val < j ∧ offset B (B.adjacentSwap j h i) = offset (B.permute (B.adjacentSwap j h)) i ∧
        offset B (B.adjacentSwap j h i) + B.size (B.adjacentSwap j h i) ≤ o) ∨
      (j + 1 < i.val ∧ offset B (B.adjacentSwap j h i) = offset (B.permute (B.adjacentSwap j h)) i ∧
        o + a + b ≤ offset B (B.adjacentSwap j h i)) := by
    rcases lt_trichotomy i.val j with hij | hij | hij
    · have hfix := adjacentSwap_apply_of_ne B j h i (by omega) (by omega)
      refine Or.inr (Or.inr (Or.inl ⟨hij, ?_, ?_⟩)) <;> rw [hfix]
      · exact (hCoff i (by omega)).symm
      · rw [← ho]
        exact offset_add_size_le B (show i < J from hij)
    · have hiJ : i = J := Fin.ext hij
      rw [hiJ, hsJ]
      exact Or.inl ⟨rfl, hoJ1, hb⟩
    · rcases Nat.lt_or_ge (j + 1) i.val with hij' | hij'
      · have hfix := adjacentSwap_apply_of_ne B j h i (by omega) (by omega)
        refine Or.inr (Or.inr (Or.inr ⟨hij', ?_, ?_⟩)) <;> rw [hfix]
        · exact (hCoff i (by omega)).symm
        · have := offset_add_size_le B (show J1 < i from hij')
          omega
      · have hiJ : i = J1 := Fin.ext (by simp only [J1]; omega)
        rw [hiJ, hsJ1]
        exact Or.inr (Or.inl ⟨rfl, ho, ha⟩)
  have hCi : (i.val = j → offset (B.permute (B.adjacentSwap j h)) i = o) ∧ (i.val = j + 1 → offset (B.permute (B.adjacentSwap j h)) i = o + b) := by
    constructor
    · intro hij
      rw [show i = J from Fin.ext hij]
      exact hCJ
    · intro hij
      rw [show i = J1 from Fin.ext hij]
      exact hCJ1
  by_cases him : i' = (B.permute (B.adjacentSwap j h)).adjacentMergeIndex j h
  · subst him
    rw [singleBlockPerm_index_same, index_val_eq_offset, hDm, hσ]
    rw [hDm] at hkv
    have hCJ1a : (B.permute (B.adjacentSwap j h)).size ⟨j + 1, h⟩ = a := hCsJ1
    have hCJb : (B.permute (B.adjacentSwap j h)).size ⟨j, by omega⟩ = b := hCsJ
    rw [hCJ1a, hCJb]
    rcases hBs with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · rw [hCi.1 h1]
      split_ifs <;> omega
    · rw [hCi.2 h1]
      split_ifs <;> omega
    · omega
    · omega
  · rw [singleBlockPerm_index_of_ne _ _ _ him, index_val_eq_offset]
    have hi'j : i'.val ≠ j := fun e => him (Fin.ext e)
    rcases Nat.lt_or_gt_of_ne hi'j with hi'j | hi'j
    · have hD := hDlt i' hi'j
      rcases hBs with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · omega
      · omega
      · omega
      · omega
    · have hD := hDgt i' hi'j
      rcases hBs with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · omega
      · omega
      · omega
      · omega

end AdjacentSwap

section Adelic

variable {F : Type u} [Field F] [NumberField F] {N : ℕ}

local notation "RF" => CommRingCat.of F
local notation "GLG" => groupScheme (Fin N) (CommRingCat.of F)

private local instance (d : ℕ) : IsAffine (groupScheme (Fin d) (CommRingCat.of F)).X.left :=
  isAffine_groupScheme (Fin d) (CommRingCat.of F)

private local instance (d : ℕ) : Smooth (groupScheme (Fin d) (CommRingCat.of F)).X.hom :=
  smoothStatement (Fin d) (CommRingCat.of F)

private local instance (d : ℕ) :
    LocallyOfFiniteType (groupScheme (Fin d) (CommRingCat.of F)).X.hom :=
  inferInstance

private local instance (r s : ℕ) : MeasurableSpace (Matrix (Fin r) (Fin s) (Adeles F)) := borel _

private local instance (r s : ℕ) : BorelSpace (Matrix (Fin r) (Fin s) (Adeles F)) := ⟨rfl⟩

variable (F) in
/-- The adelic point of a rational permutation point of `GL_d` is the permutation matrix. -/
theorem adelicEquiv_innerAdelicPoint_permPoint (d : ℕ) (w : Equiv.Perm (Fin d)) :
    GeneralLinearGroupPoints.adelicEquiv F d
        (Langlands.Automorphic.GroupSchemeFunctions.innerAdelicPoint F
          (groupScheme (Fin d) (CommRingCat.of F)) (permPoint (CommRingCat.of F) w)) =
      permGL (Adeles F) w :=
  Langlands.Global.GeneralLinearResidual.adelicHomeomorph_innerAdelicPoint_permPoint (F := F) d w

variable (F) in
/-- **The embedding of the merged block.** For adjacent blocks `j`, `j + 1` of a block shape `C`
of `GL_N`, the homomorphism from the adelic points of `GL_d`, `d` the size of the merged block of
`C.adjacentMerge j h`, to the adelic points of `GL_N`, placing a matrix in the merged block and
the identity in the other blocks. -/
def adjacentMergeBlockEmbedding (C : BlockShape N) (j : ℕ) (h : j + 1 < C.length) :
    AdelicGroupPoints F
        (groupScheme (Fin ((C.adjacentMerge j h).size (C.adjacentMergeIndex j h))) RF) →*
      AdelicGroupPoints F GLG :=
  (GeneralLinearGroupPoints.adelicEquiv F N).symm.toMonoidHom.comp
    ((blockShapeSingleEmbedding (C.adjacentMerge j h) (Adeles F) (C.adjacentMergeIndex j h)).comp
      (GeneralLinearGroupPoints.adelicEquiv F _).toMonoidHom)

theorem adjacentMergeLeviPoint_eq_blockEmbedding (C : BlockShape N) (j : ℕ)
    (h : j + 1 < C.length)
    (X : Matrix (Fin (C.size ⟨j, by omega⟩)) (Fin (C.size ⟨j + 1, h⟩)) (Adeles F)) :
    adjacentMergeLeviPoint C j h X =
      adjacentMergeBlockEmbedding F C j h
        ((GeneralLinearBlockUnipotent.adelicCoordinates F (adjacentMerge_size_eq C j h)).symm
          (Multiplicative.ofAdd X)).val := by
  have hcoord : GeneralLinearGroupPoints.adelicEquiv F _
      ((GeneralLinearBlockUnipotent.adelicCoordinates F (adjacentMerge_size_eq C j h)).symm
        (Multiplicative.ofAdd X)).val =
        Langlands.GeneralLinear.blockUnipotent (adjacentMerge_size_eq C j h) X :=
    (GeneralLinearGroupPoints.adelicEquiv F _).apply_symm_apply
      (Langlands.GeneralLinear.blockUnipotent (adjacentMerge_size_eq C j h) X)
  change _ = (GeneralLinearGroupPoints.adelicEquiv F N).symm
    (blockShapeSingleEmbedding (C.adjacentMerge j h) (Adeles F) (C.adjacentMergeIndex j h)
      (GeneralLinearGroupPoints.adelicEquiv F _
        ((GeneralLinearBlockUnipotent.adelicCoordinates F (adjacentMerge_size_eq C j h)).symm
          (Multiplicative.ofAdd X)).val))
  rw [hcoord]
  rfl

variable (B : BlockShape N) (j : ℕ) (h : j + 1 < B.length)

/-- **The Weyl point of an adjacent block swap is the embedded two-block swap point.** The adelic
point of the permutation point of `B.blockPermutation (B.adjacentSwap j h)` is the image of the
two-block swap point of `GL_{a+b}` under the embedding of the merged block. -/
theorem innerAdelicPoint_permPoint_adjacentSwap :
    Langlands.Automorphic.GroupSchemeFunctions.innerAdelicPoint F GLG
        (permPoint RF (B.blockPermutation (B.adjacentSwap j h))) =
      adjacentMergeBlockEmbedding F (B.permute (B.adjacentSwap j h)) j h
        (Langlands.Automorphic.GroupSchemeFunctions.innerAdelicPoint F _
          (GeneralLinearResidual.blockSwapPoint (F := F) (adjacentSwap_size_add B j h))) := by
  apply (GeneralLinearGroupPoints.adelicEquiv F N).injective
  rw [adelicEquiv_innerAdelicPoint_permPoint, blockPermutation_adjacentSwap,
    permGL_singleBlockPerm]
  change _ = GeneralLinearGroupPoints.adelicEquiv F N ((GeneralLinearGroupPoints.adelicEquiv F N).symm
    (blockShapeSingleEmbedding _ (Adeles F) _
      (GeneralLinearGroupPoints.adelicEquiv F _
        (Langlands.Automorphic.GroupSchemeFunctions.innerAdelicPoint F _
          (permPoint RF (blockSwap (adjacentSwap_size_add B j h))⁻¹)))))
  rw [MulEquiv.apply_symm_apply, adelicEquiv_innerAdelicPoint_permPoint]

section Swap

open Langlands.Automorphic.GroupSchemeFunctions
open Langlands.Global.AdelicGroupPoints GeneralLinearBlockSemidirect

private local instance :
    IsAffine (blockParabolicScheme (Fin N) RF (blockShapeWeight B)).X.left :=
  AdelicBlockEisensteinGeometry.blockParabolic_isAffine F B

private local instance :
    IsClosedImmersion (blockParabolicHom (Fin N) RF (blockShapeWeight B)).hom.hom.left :=
  isClosedSubgroup_blockParabolicHom (Fin N) RF (blockShapeWeight B)

set_option maxHeartbeats 800000 in
/-- **The adjacent swap intertwining integral in stages.** For the standard parabolic of a block
shape `B` of `GL_N` and the transposition of its blocks `j` and `j + 1`, of sizes `a` and `b`, the
elementary intertwining integral at the permutation point of `B.blockPermutation (B.adjacentSwap
j h)` is the integral over `X ∈ M_{b×a}(𝔸)` of `φ_λ(ι(w₂⁻¹ u(X)) g)`, where `ι` is the embedding
`adjacentMergeBlockEmbedding` of `GL_{b+a}` as the merged block, `w₂` is the two-block swap
point of `GL_{b+a}` (`blockSwapPoint`), `u(X) = [[1, X], [0, 1]]` and the measure is
`rectangleMeasure F b a`. This is the two-block swap integral of `GL_{b+a}` in matrix coordinates
for the function `y ↦ φ_λ(ι(y) g)`. -/
theorem intertwiningIntegral_adjacentSwap_eq_blockSwap
    {U V : GroupScheme (Spec (CommRingCat.of F))}
    (iU : U ⟶ blockParabolicScheme (Fin N) RF (blockShapeWeight B)) (jV : V ⟶ GLG)
    [IsAffine V.X.left] [IsClosedImmersion jV.hom.hom.left]
    (hU : SubgroupFunctor.range (iU ≫ blockParabolicHom (Fin N) RF (blockShapeWeight B)) =
      blockUnipotent (Fin N) RF (blockShapeWeight B))
    (hV : SubgroupFunctor.range jV =
      blockUnipotent (Fin N) RF (blockShapeWeight (B.permute (B.adjacentSwap j h))))
    (hUu : IsUnipotent U) {φ : AdelicGroupPoints F GLG → ℂ}
    (hφ : IsLeftInvariantUnder F GLG
      (parabolicUnipotentImage F (blockParabolicHom (Fin N) RF (blockShapeWeight B)) iU) φ)
    (hφc : Continuous φ)
    (lam : ComplexCharacterParameter F (blockParabolicScheme (Fin N) RF (blockShapeWeight B)))
    (g : AdelicGroupPoints F GLG) :
    (AdelicBlockEisensteinGeometry.isIwasawaCompact_blockParabolic F B).intertwiningIntegral iU jV
        (permPoint RF (B.blockPermutation (B.adjacentSwap j h))) φ lam g =
      ∫ X, (AdelicBlockEisensteinGeometry.isIwasawaCompact_blockParabolic F B).parameterTwist φ lam
          (adjacentMergeBlockEmbedding F (B.permute (B.adjacentSwap j h)) j h
            ((innerAdelicPoint F _
                (GeneralLinearResidual.blockSwapPoint (F := F) (adjacentSwap_size_add B j h)))⁻¹ *
              ((GeneralLinearBlockUnipotent.adelicCoordinates F
                (adjacentMerge_size_eq (B.permute (B.adjacentSwap j h)) j h)).symm
                  (Multiplicative.ofAdd X)).val) * g)
        ∂RankinSelbergGlobal.rectangleMeasure F
          ((B.permute (B.adjacentSwap j h)).size ⟨j, Nat.lt_of_succ_lt h⟩)
          ((B.permute (B.adjacentSwap j h)).size ⟨j + 1, h⟩) := by
  rw [intertwiningIntegral_adjacentSwap_eq_rectangle B j h iU jV hU hV hUu hφ hφc lam g]
  refine integral_congr_ae (Filter.Eventually.of_forall fun X => ?_)
  dsimp only
  rw [innerAdelicPoint_permPoint_adjacentSwap, adjacentMergeLeviPoint_eq_blockEmbedding, map_mul,
    map_inv]

end Swap

end Adelic

end Langlands.Global.GeneralLinearIntertwiningLevi
