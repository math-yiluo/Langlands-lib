import Langlands.Representation.NormalizedIntertwining.CocycleAdjacentStages
import Langlands.Representation.NormalizedIntertwining.CocycleAdjacentTwoBlock

/-! # Standard coordinates in the merged Levi for an adjacent swap -/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear Geometric

universe uF

private theorem index_eq_of_position {N : ℕ} (B : BlockShape N) {i j : Fin B.length}
    {a : Fin (B.size i)} {b : Fin (B.size j)} (h : i = j) (hab : a.val = b.val) :
    B.index i a = B.index j b := by
  subst j
  exact congrArg (B.index i) (Fin.ext hab)

private theorem index_val_two {n : ℕ} (S : BlockShape n) (hlen : S.length = 2)
    (b : Fin S.length) (a : Fin (S.size b)) :
    (S.index b a).val = (if b.val = 0 then 0 else S.size ⟨0, by omega⟩) + a.val := by
  rcases b with ⟨b, hb⟩
  change (S.indexEquiv ⟨⟨b, hb⟩, a⟩).val = _
  rw [BlockShape.indexEquiv, Equiv.trans_apply, finCongr_apply, Fin.val_cast,
    finSigmaFinEquiv_apply]
  rcases (show b = 0 ∨ b = 1 by omega) with hb0 | hb1
  · subst b
    simp
  · subst b
    change (∑ k : Fin 1, S.size (Fin.castLE (by omega : 1 ≤ S.length) k)) + a.val =
      S.size ⟨0, by omega⟩ + a.val
    rw [Fin.sum_univ_one]
    rfl

variable {N : ℕ} (B : BlockShape N) {i j : Fin B.length} (hij : i.val + 1 = j.val)

local notation "bound" => (Eq.mp (congrArg (· < B.length) hij.symm) j.isLt)
local notation "C" => B.adjacentMerge i.val bound
local notation "m" => B.adjacentMergeIndex i.val bound
local notation "S" => B.adjacentRefinement i.val bound m
local notation "S'" => B.adjacentSwapRefinement i.val bound m
local notation "P" => permutedShape B (Equiv.swap i j)

/-- The merged slot has the sum of the two exchanged block sizes. -/
theorem adjacentMergedRank : (C).size m = B.size i + B.size j := by
  have hj : (⟨i.val + 1, bound⟩ : Fin B.length) = j := Fin.ext hij
  have hi : (⟨i.val, i.isLt⟩ : Fin B.length) = i := Fin.ext rfl
  exact (B.adjacentMerge_size_merged i.val bound).trans
    (congrArg₂ (· + ·) (congrArg B.size hi) (congrArg B.size hj))

/-- The standard inclusion of the merged slot, numbered as two consecutive blocks. -/
def adjacentMergedEmbedding : Fin (B.size i + B.size j) ↪ Fin N :=
  (finCongr (adjacentMergedRank B hij).symm).toEmbedding.trans ((C).index m)

private def adjacentPairLabel (a : Fin 2) : Fin B.length := if a = 0 then i else j

private theorem adjacentSwap_eq :
    B.adjacentSwap i.val bound = Equiv.swap i j := by
  have hj : (⟨i.val + 1, bound⟩ : Fin B.length) = j := Fin.ext hij
  unfold BlockShape.adjacentSwap
  rw [hj]

private theorem adjacentPairLabel_apply (b : Fin 2) :
    B.adjacentBlockEquiv i.val bound
      ⟨m, Fin.cast (B.adjacentRefinement_length_merged i.val bound).symm b⟩ =
        adjacentPairLabel B (i := i) (j := j) b := by
  apply Fin.ext
  rw [B.adjacentBlockEquiv_val]
  change i.val + b.val + (if i.val < i.val then 1 else 0) = _
  fin_cases b <;> simp [adjacentPairLabel, hij]

private theorem adjacentEmbedding_index (b : Fin 2)
    (a : Fin (B.size (adjacentPairLabel B (i := i) (j := j) b))) :
    let D := Shahidi.twoBlocks (B.size i) (B.size j) (B.positive i) (B.positive j)
    ∀ (x : Fin (D.size b)), x.val = a.val →
      adjacentMergedEmbedding B hij (D.index b x) =
        B.index (adjacentPairLabel B (i := i) (j := j) b) a := by
  intro D x hxa
  let l := B.adjacentRefinement_length_merged i.val bound
  let b' := Fin.cast l.symm b
  have he := adjacentPairLabel_apply B hij b
  let a' : Fin ((S).size b') := Fin.cast
    ((B.adjacentBlock_size i.val bound ⟨m, b'⟩).trans (congrArg B.size he)).symm a
  change (C).index m (Fin.cast (adjacentMergedRank B hij).symm (D.index b x)) = _
  calc
    _ = (C).index m ((S).index b' a') := by
      apply congrArg ((C).index m)
      apply Fin.ext
      rw [Fin.val_cast, index_val_two D rfl, index_val_two S l]
      have hsize : (S).size ⟨0, by rw [l]; decide⟩ = B.size i :=
        (B.adjacentBlock_size i.val bound
          ⟨m, Fin.cast l.symm (0 : Fin 2)⟩).trans
          (congrArg B.size (adjacentPairLabel_apply B hij 0))
      change (if b.val = 0 then 0 else B.size i) + x.val =
        (if b.val = 0 then 0 else (S).size _) + a.val
      rw [hsize, hxa]
    _ = B.index _ _ := B.adjacent_index i.val bound m b' a'
    _ = _ := index_eq_of_position B he rfl

/-- The first block in the merged slot uses the original first block's coordinates. -/
theorem adjacentMergedEmbedding_first (a : Fin (B.size i)) :
    adjacentMergedEmbedding B hij (a.castAdd (B.size j)) = B.index i a := by
  rw [← Shahidi.twoBlocks_index_first (B.positive i) (B.positive j)]
  exact adjacentEmbedding_index B hij 0 a a rfl

/-- The second block in the merged slot uses the original second block's coordinates. -/
theorem adjacentMergedEmbedding_second (a : Fin (B.size j)) :
    adjacentMergedEmbedding B hij (a.natAdd (B.size i)) = B.index j a := by
  rw [← Shahidi.twoBlocks_index_second (B.positive i) (B.positive j)]
  exact adjacentEmbedding_index B hij 1 a a rfl

private theorem adjacentSwappedFirstSize : (P).size i = B.size j := by
  change B.size ((Equiv.swap i j).symm i) = B.size j
  rw [Equiv.symm_swap, Equiv.swap_apply_left]

private theorem adjacentSwappedSecondSize : (P).size j = B.size i := by
  change B.size ((Equiv.swap i j).symm j) = B.size i
  rw [Equiv.symm_swap, Equiv.swap_apply_right]

private theorem permute_index_eq {e e' : Equiv.Perm (Fin B.length)}
    (h : e = e') {b b' : Fin B.length} (hb : b = b')
    {a : Fin ((B.permute e).size b)} {a' : Fin ((B.permute e').size b')}
    (ha : a.val = a'.val) : (B.permute e).index b a = (B.permute e').index b' a' := by
  subst e'
  exact index_eq_of_position (B.permute e) hb ha

private theorem adjacentSwappedEmbedding_index (b : Fin 2)
    (a : Fin ((P).size (adjacentPairLabel B (i := i) (j := j) b))) :
    let D := Shahidi.twoBlocks (B.size j) (B.size i) (B.positive j) (B.positive i)
    ∀ (x : Fin (D.size b)), x.val = a.val →
      adjacentMergedEmbedding B hij (Fin.cast (Nat.add_comm (B.size j) (B.size i))
        (D.index b x)) = (P).index (adjacentPairLabel B (i := i) (j := j) b) a := by
  intro D x hxa
  let l := (B.adjacentSwapRefinement_length i.val bound m).trans
    (B.adjacentRefinement_length_merged i.val bound)
  let b' := Fin.cast l.symm b
  let e := B.adjacentSwap i.val bound
  have he : B.adjacentSwapBlockEquiv i.val bound ⟨m, b'⟩ =
      adjacentPairLabel B (i := i) (j := j) b :=
    (B.adjacentSwapBlockEquiv_apply i.val bound _).trans (adjacentPairLabel_apply B hij b)
  have hperm : e = (Equiv.swap i j)⁻¹ :=
    (adjacentSwap_eq B hij).trans (Equiv.symm_swap i j).symm
  let w : e (B.adjacentSwapBlockEquiv i.val bound ⟨m, b'⟩) =
      (Equiv.swap i j)⁻¹ (adjacentPairLabel B (i := i) (j := j) b) :=
    congrArg₂ (fun (t : Equiv.Perm (Fin B.length)) z => t z) hperm he
  let a' : Fin ((S').size b') := Fin.cast
    ((B.adjacentSwapBlock_size i.val bound ⟨m, b'⟩).trans (congrArg B.size w)).symm a
  change (C).index m (Fin.cast (adjacentMergedRank B hij).symm
    (Fin.cast (Nat.add_comm (B.size j) (B.size i)) (D.index b x))) = _
  calc
    _ = (C).index m ((S').index b' a') := by
      apply congrArg ((C).index m)
      apply Fin.ext
      rw [Fin.val_cast, Fin.val_cast, index_val_two D rfl, index_val_two S' l]
      have hsize : (S').size ⟨0, by rw [l]; decide⟩ = B.size j :=
        (B.adjacentSwapRefinement_size_merged i.val bound _).trans
          (congrArg B.size (Fin.ext (by simpa using hij : i.val + 1 - 0 = j.val)))
      change (if b.val = 0 then 0 else B.size j) + x.val =
        (if b.val = 0 then 0 else (S').size _) + a.val
      rw [hsize, hxa]
    _ = (B.permute e).index (B.adjacentSwapBlockEquiv i.val bound ⟨m, b'⟩)
        (Fin.cast (B.adjacentSwapBlock_size i.val bound ⟨m, b'⟩) a') :=
      B.adjacentSwap_index i.val bound m b' a'
    _ = _ := permute_index_eq B hperm he rfl

/-- In the swapped shape the first block in the merged slot has the original second rank. -/
theorem adjacentMergedEmbedding_swappedFirst (a : Fin (B.size j)) :
    adjacentMergedEmbedding B hij
        (Fin.cast (Nat.add_comm (B.size j) (B.size i)) (a.castAdd (B.size i))) =
      (P).index i (Fin.cast (adjacentSwappedFirstSize B).symm a) := by
  rw [← Shahidi.twoBlocks_index_first (B.positive j) (B.positive i)]
  exact adjacentSwappedEmbedding_index B hij 0 _ a rfl

/-- In the swapped shape the second block in the merged slot has the original first rank. -/
theorem adjacentMergedEmbedding_swappedSecond (a : Fin (B.size i)) :
    adjacentMergedEmbedding B hij
        (Fin.cast (Nat.add_comm (B.size j) (B.size i)) (a.natAdd (B.size j))) =
      (P).index j (Fin.cast (adjacentSwappedSecondSize B).symm a) := by
  rw [← Shahidi.twoBlocks_index_second (B.positive j) (B.positive i)]
  exact adjacentSwappedEmbedding_index B hij 1 _ a rfl

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}

/-- Use the rank sum to write the merged Levi factor in standard two-block coordinates. -/
def adjacentMergedBlockEquiv :
    GeneralLinear ((C).size m) F.Carrier ≃* GeneralLinear (B.size i + B.size j) F.Carrier :=
  GeneralLinear.reindex (finCongr (adjacentMergedRank B hij))

private def adjacentMergedProjection :
    (C).leviSubgroup F.Carrier →* GeneralLinear (B.size i + B.size j) F.Carrier :=
  (adjacentMergedBlockEquiv (F := F) B hij).toMonoidHom.comp
    ((Pi.evalMonoidHom _ m).comp ((C).leviEquiv F.Carrier).symm.toMonoidHom)

private theorem adjacentMergedProjection_apply (g : (C).leviSubgroup F.Carrier)
    (a b : Fin (B.size i + B.size j)) :
    adjacentMergedProjection B hij g a b =
      g.val (adjacentMergedEmbedding B hij a) (adjacentMergedEmbedding B hij b) := rfl

private theorem adjacentMergedProjection_radical
    (Y : Matrix (Fin (B.size j)) (Fin (B.size i)) F.Carrier) :
    adjacentMergedProjection B hij
        ⟨adjacentRectangleRadical B hij Y, inversionRadical_mem_adjacentMergeLevi B hij _⟩ =
      Shahidi.intertwiningUnipotent (B.size i) (B.size j) F.Carrier Y := by
  let e := finCongr (Nat.add_comm (B.size j) (B.size i))
  apply Matrix.GeneralLinearGroup.ext
  intro a b
  obtain ⟨a, rfl⟩ := e.surjective a
  obtain ⟨b, rfl⟩ := e.surjective b
  rw [adjacentMergedProjection_apply]
  change adjacentRectangleRadical B hij Y
    (adjacentMergedEmbedding B hij (Fin.cast (Nat.add_comm (B.size j) (B.size i)) a))
    (adjacentMergedEmbedding B hij (Fin.cast (Nat.add_comm (B.size j) (B.size i)) b)) =
    Shahidi.upper _ _ _ Y a b
  induction a using Fin.addCases <;> induction b using Fin.addCases
  · rename_i x y
    rw [adjacentMergedEmbedding_swappedFirst, adjacentMergedEmbedding_swappedFirst,
      Shahidi.upper_first_first]
    refine ((P).radicalMatrix_apply_same F.Carrier _ i _ _).trans ?_
    simp only [Fin.cast_inj]
  · rename_i x y
    rw [adjacentMergedEmbedding_swappedFirst, adjacentMergedEmbedding_swappedSecond,
      Shahidi.upper_first_second, adjacentRectangleRadical_apply]
    exact congrArg₂ Y (Fin.ext rfl) (Fin.ext rfl)
  · rename_i x y
    have hlt : i < j := by
      change i.val < j.val
      omega
    rw [adjacentMergedEmbedding_swappedSecond, adjacentMergedEmbedding_swappedFirst,
      Shahidi.upper_second_first]
    exact (P).radicalMatrix_apply_lower F.Carrier _ hlt _ _
  · rename_i x y
    rw [adjacentMergedEmbedding_swappedSecond, adjacentMergedEmbedding_swappedSecond,
      Shahidi.upper_second_second]
    refine ((P).radicalMatrix_apply_same F.Carrier _ j _ _).trans ?_
    simp only [Fin.cast_inj]

private theorem adjacentCoordinatePerm_symm_embedding (b : Fin (B.size i + B.size j)) :
    (coordinatePerm B (Equiv.swap i j)).symm (adjacentMergedEmbedding B hij b) =
      adjacentMergedEmbedding B hij (Shahidi.blockWeylPermutation (B.size i) (B.size j) b) := by
  obtain ⟨b, rfl⟩ := (finCongr (Nat.add_comm (B.size j) (B.size i))).surjective b
  simp only [finCongr_apply]
  induction b using Fin.addCases
  · rename_i x
    rw [adjacentMergedEmbedding_swappedFirst, Shahidi.blockWeylPermutation_first,
      adjacentMergedEmbedding_second]
    have h : (Equiv.swap i j)⁻¹ i = j := by
      change (Equiv.swap i j).symm i = j
      rw [Equiv.symm_swap, Equiv.swap_apply_left]
    exact (B.blockPermutation_symm_index (Equiv.swap i j)⁻¹ i _).trans
      (index_eq_of_position B h rfl)
  · rename_i x
    rw [adjacentMergedEmbedding_swappedSecond, Shahidi.blockWeylPermutation_second,
      adjacentMergedEmbedding_first]
    have h : (Equiv.swap i j)⁻¹ j = i := by
      change (Equiv.swap i j).symm j = i
      rw [Equiv.symm_swap, Equiv.swap_apply_right]
    exact (B.blockPermutation_symm_index (Equiv.swap i j)⁻¹ j _).trans
      (index_eq_of_position B h rfl)

include hij in
private theorem adjacentLift_inverse_apply (a b : Fin N) :
    (weylRepresentative (F := F) B (Equiv.swap i j))⁻¹ a b =
      (((adjacentLiftSigns (F := F) B i j (blockIndex B a))⁻¹ : F.Carrierˣ) : F.Carrier) *
        (permutation N F.Carrier (coordinatePerm B (Equiv.swap i j)))⁻¹ a b := by
  rw [weylRepresentative_adjacent B hij, mul_inv_rev, ← B.blockScalar_inv]
  let g := (permutation N F.Carrier (coordinatePerm B (Equiv.swap i j)))⁻¹
  change (((B.blockScalar F.Carrier (adjacentLiftSigns (F := F) B i j)⁻¹ :
    Matrix (Fin N) (Fin N) F.Carrier) * (g : Matrix (Fin N) (Fin N) F.Carrier)) a b) = _
  rw [B.coe_blockScalar, Matrix.diagonal_mul]
  rfl

local notation "D" => Shahidi.twoBlocks (B.size i) (B.size j) (B.positive i) (B.positive j)

private theorem adjacentLiftSigns_embedding (a : Fin (B.size i + B.size j)) :
    adjacentLiftSigns (F := F) B i j (blockIndex B (adjacentMergedEmbedding B hij a)) =
      adjacentLiftSigns (F := F) (D) (0 : Fin 2) (1 : Fin 2) (blockIndex (D) a) := by
  induction a using Fin.addCases
  · rename_i x
    rw [adjacentMergedEmbedding_first, ← Shahidi.twoBlocks_index_first (B.positive i) (B.positive j),
      blockIndex_index B i x, blockIndex_index (D) (0 : Fin 2) x]
    simp [adjacentLiftSigns]
  · rename_i x
    rw [adjacentMergedEmbedding_second, ← Shahidi.twoBlocks_index_second (B.positive i) (B.positive j),
      blockIndex_index B j x, blockIndex_index (D) (1 : Fin 2) x]
    have hji : j ≠ i := fun h => by
      have := congrArg Fin.val h
      omega
    simp [adjacentLiftSigns, hji]

private theorem adjacentMergedProjection_weyl_inv :
    adjacentMergedProjection (F := F) B hij
        (⟨weylRepresentative (F := F) B (Equiv.swap i j),
          weylRepresentative_mem_adjacentMergeLevi B hij⟩ : (C).leviSubgroup F.Carrier)⁻¹ =
      (weylRepresentative (F := F) (D) (Equiv.swap (0 : Fin 2) 1))⁻¹ := by
  apply Matrix.GeneralLinearGroup.ext
  intro a b
  rw [adjacentMergedProjection_apply]
  change (weylRepresentative (F := F) B (Equiv.swap i j))⁻¹
      (adjacentMergedEmbedding B hij a) (adjacentMergedEmbedding B hij b) = _
  rw [adjacentLift_inverse_apply B hij, adjacentLift_inverse_apply (D) (i := (0 : Fin 2))
    (j := (1 : Fin 2)) rfl, adjacentLiftSigns_embedding B hij,
    permutation_twoBlocks_swap_inv, permutation_inv, permutation_entry, Shahidi.blockWeyl_entry]
  rw [show (coordinatePerm B (Equiv.swap i j))⁻¹ _ = _ from
    adjacentCoordinatePerm_symm_embedding B hij b]
  simp only [(adjacentMergedEmbedding B hij).injective.eq_iff]

/-- The projected integration point is the signed two-block Weyl inverse followed by
the two-block inversion radical, with the original rectangular coordinates. -/
theorem adjacentMergedBlockEquiv_inversionLeviPoint
    (Y : Matrix (Fin (B.size j)) (Fin (B.size i)) F.Carrier) :
    adjacentMergedBlockEquiv (F := F) B hij (adjacentInversionLeviPoint B hij Y m) =
      (weylRepresentative (F := F) (D) (Equiv.swap (0 : Fin 2) 1))⁻¹ *
        Shahidi.intertwiningUnipotent (B.size i) (B.size j) F.Carrier Y := by
  change adjacentMergedProjection B hij (_ * _) = _
  rw [map_mul, adjacentMergedProjection_weyl_inv, adjacentMergedProjection_radical]

private theorem adjacentOuterBlockCoordinates (k : Fin (C).length) (hk : k ≠ m) :
    ∃ (b : Fin B.length) (_ : b ≠ i) (_ : b ≠ j)
      (h : (C).size k = B.size b) (h' : (C).size k = (P).size b),
      ∀ x : Fin ((C).size k),
        (C).index k x = B.index b (Fin.cast h x) ∧
        (C).index k x = (P).index b (Fin.cast h' x) := by
  let R := B.adjacentRefinement i.val bound k
  let R' := B.adjacentSwapRefinement i.val bound k
  have hkval : k.val ≠ i.val := fun h => hk (Fin.ext h)
  have hlen : R.length = 1 := B.adjacentRefinement_length_of_ne i.val bound k hkval
  have hlen' : R'.length = 1 := (B.adjacentSwapRefinement_length i.val bound k).trans hlen
  let q : Fin R.length := ⟨0, by omega⟩
  let q' : Fin R'.length := ⟨0, by omega⟩
  let b := B.adjacentBlockEquiv i.val bound ⟨k, q⟩
  have hbval : b.val = k.val + (if i.val < k.val then 1 else 0) := by
    have h := B.adjacentBlockEquiv_val i.val bound ⟨k, q⟩
    change b.val = k.val + 0 + (if i.val < k.val then 1 else 0) at h
    simpa only [Nat.add_zero] using h
  have hbi : b ≠ i := fun h => by
    rw [h] at hbval
    split_ifs at hbval <;> omega
  have hbj : b ≠ j := fun h => by
    rw [h] at hbval
    split_ifs at hbval <;> omega
  have hb' : (B.adjacentSwapBlockEquiv i.val bound ⟨k, q'⟩ : Fin B.length) = b :=
    B.adjacentSwapBlockEquiv_apply i.val bound _
  have hperm : B.adjacentSwap i.val bound = (Equiv.swap i j)⁻¹ :=
    (adjacentSwap_eq B hij).trans (Equiv.symm_swap i j).symm
  have h : (C).size k = B.size b :=
    (R.singleBlock_size hlen q).symm.trans (B.adjacentBlock_size i.val bound ⟨k, q⟩)
  have h' : (C).size k = (P).size b := by
    change (C).size k = B.size ((Equiv.swap i j).symm b)
    rw [Equiv.symm_swap, Equiv.swap_apply_of_ne_of_ne hbi hbj]
    exact h
  refine ⟨b, hbi, hbj, h, h', fun x => ⟨?_, ?_⟩⟩
  · let a := Fin.cast (R.singleBlock_size hlen q).symm x
    have ha : R.index q a = x := Fin.ext (R.singleBlock_index_val hlen q a)
    calc
      (C).index k x = (C).index k (R.index q a) := congrArg ((C).index k) ha.symm
      _ = _ := B.adjacent_index i.val bound k q a
  · let a := Fin.cast (R'.singleBlock_size hlen' q').symm x
    have ha : R'.index q' a = x := Fin.ext (R'.singleBlock_index_val hlen' q' a)
    calc
      (C).index k x = (C).index k (R'.index q' a) := congrArg ((C).index k) ha.symm
      _ = _ := (B.adjacentSwap_index i.val bound k q' a).trans
        (permute_index_eq B hperm hb' (a' := Fin.cast h' x) rfl)

/-- Every factor outside the merged slot is the identity at the adjacent integration point. -/
theorem adjacentInversionLeviPoint_apply_of_ne
    (Y : Matrix (Fin (B.size j)) (Fin (B.size i)) F.Carrier)
    (k : Fin (C).length) (hk : k ≠ m) : adjacentInversionLeviPoint B hij Y k = 1 := by
  obtain ⟨b, hbi, hbj, h, h', hcoords⟩ := adjacentOuterBlockCoordinates B hij k hk
  let w : (C).leviSubgroup F.Carrier :=
    ⟨weylRepresentative B (Equiv.swap i j), weylRepresentative_mem_adjacentMergeLevi B hij⟩
  let u : (C).leviSubgroup F.Carrier :=
    ⟨adjacentRectangleRadical B hij Y, inversionRadical_mem_adjacentMergeLevi B hij _⟩
  let f := (Pi.evalMonoidHom _ k).comp ((C).leviEquiv F.Carrier).symm.toMonoidHom
  have hw : f w⁻¹ = 1 := by
    have hswap : (Equiv.swap i j)⁻¹ b = b := by
      change (Equiv.swap i j).symm b = b
      rw [Equiv.symm_swap, Equiv.swap_apply_of_ne_of_ne hbi hbj]
    have hfix (x : Fin ((C).size k)) :
        (coordinatePerm B (Equiv.swap i j))⁻¹ ((C).index k x) = (C).index k x :=
      (congrArg (fun z => (coordinatePerm B (Equiv.swap i j))⁻¹ z) (hcoords x).2).trans
        ((B.blockPermutation_symm_index (Equiv.swap i j)⁻¹ b _).trans
          ((index_eq_of_position B hswap (b := Fin.cast h x) rfl).trans (hcoords x).1.symm))
    have hs (x : Fin ((C).size k)) :
        adjacentLiftSigns (F := F) B i j (blockIndex B ((C).index k x)) = 1 := by
      rw [(hcoords x).1, blockIndex_index]
      simp [adjacentLiftSigns, hbi]
    apply Matrix.GeneralLinearGroup.ext
    intro x y
    change (weylRepresentative (F := F) B (Equiv.swap i j))⁻¹ ((C).index k x) ((C).index k y) =
      if x = y then 1 else 0
    rw [adjacentLift_inverse_apply B hij, hs, inv_one, Units.val_one, one_mul,
      permutation_inv, permutation_entry, hfix]
    simp only [((C).index k).injective.eq_iff, eq_comm]
  have hu : f u = 1 := by
    apply Matrix.GeneralLinearGroup.ext
    intro x y
    change adjacentRectangleRadical B hij Y ((C).index k x) ((C).index k y) =
      if x = y then 1 else 0
    rw [(hcoords x).2, (hcoords y).2]
    refine ((P).radicalMatrix_apply_same F.Carrier _ b _ _).trans ?_
    simp only [Fin.cast_inj]
  change f (w⁻¹ * u) = 1
  rw [map_mul, hw, hu, one_mul]

end Langlands.NormalizedIntertwining
