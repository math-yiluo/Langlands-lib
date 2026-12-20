import Langlands.Endoscopy.GenericIntertwining.BlockJacquet
import Langlands.Representation.NormalizedIntertwining.CocycleAdjacentSlice
import Langlands.Group.GL.BlockLeviPart

/-! # Factoring the signed long element at an adjacent pair -/

noncomputable section

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

namespace Langlands.Endoscopy.GenericIntertwining.BlockLine

open GeneralLinear NormalizedIntertwining BlockModels Geometric

universe u
variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
  {N : ℕ} (B : BlockShape N) {i j : Fin B.length} (hij : i.val + 1 = j.val)

local notation "bound" => (Eq.mp (congrArg (· < B.length) hij.symm) j.isLt)
local notation "D" => B.adjacentMerge i.val bound
local notation "t" => (Equiv.swap i j)
local notation "B'" => (permutedShape B t)
local notation "Q" => Shahidi.twoBlocks (B.size i) (B.size j) (B.positive i) (B.positive j)
local notation "τ" => (Equiv.swap (0 : Fin 2) 1)

local notation "d" => (B.size i + B.size j)
local notation "Q'" => (permutedShape (Q) τ)
local notation "m" => (B.adjacentMergeIndex i.val bound)
local notation "κ" => (adjacentMergedEmbedding B hij)
local notation "I₂" => (adjacentPairEmbedding (F := F) B hij)
local notation "w" => (Equiv.Perm.viaFintypeEmbedding (Equiv.symm (BlockShape.reversePermutation (Q))) κ)
local notation "w'" => (Equiv.Perm.viaFintypeEmbedding (Equiv.symm (BlockShape.reversePermutation (Q'))) κ)

private theorem perm_ext_reversed {x y : Equiv.Perm (Fin N)}
    (h : ∀ a b, (a, b) ∈ reversedPairs x ↔ (a, b) ∈ reversedPairs y) : x = y := by
  have hord : StrictMono (fun i => x (y.symm i)) := by
    intro i j hij
    obtain ⟨a, rfl⟩ := y.surjective i
    obtain ⟨b, rfl⟩ := y.surjective j
    simp only [Equiv.symm_apply_apply]
    have hne : a ≠ b := fun he => hij.ne (congrArg y he)
    rcases lt_or_gt_of_ne hne with hab | hba
    · have hh := h a b
      rw [mem_reversedPairs_of_lt hab, mem_reversedPairs_of_lt hab] at hh
      exact lt_of_le_of_ne (not_lt.mp (mt hh.mp hij.not_gt)) (x.injective.ne hne)
    · exact (mem_reversedPairs_of_lt hba).mp ((h b a).mpr ((mem_reversedPairs_of_lt hba).mpr hij))
  apply Equiv.ext
  intro a
  simpa using congrFun hord.eq_id (y a)

private theorem reversed_rev {n : ℕ} (a b : Fin n) :
    (a, b) ∈ reversedPairs Fin.revPerm ↔ a ≠ b := by
  simp only [mem_reversedPairs, Fin.revPerm_apply, Fin.rev_lt_rev, iff_self, and_true]

private theorem reversed_long (a b : Fin N) :
    (a, b) ∈ reversedPairs B.reversePermutation.symm ↔ blockIndex B a ≠ blockIndex B b :=
  (mem_reversedPairs_coordinatePerm_iff B Fin.revPerm a b).trans (reversed_rev _ _)

/-- The merged slot uses the given coordinates in increasing order. -/
theorem pairWindow_mono : StrictMono κ :=
  fun _ _ h => index_strictMono (D) m h

theorem pairWindow_range (x : Fin N) : x ∈ Set.range κ ↔ blockIndex (D) x = m := by
  constructor
  · rintro ⟨a, rfl⟩
    exact blockIndex_index (D) m _
  · obtain ⟨⟨l, a⟩, rfl⟩ := (D).indexEquiv.surjective x
    change blockIndex (D) ((D).index l a) = m → _
    rw [blockIndex_index]
    rintro rfl
    exact ⟨Fin.cast (adjacentMergedRank B hij) a, rfl⟩

/-- The included matrix has its original entries on the merged slot. -/
theorem pairWindow_entry (h : GeneralLinear d F.Carrier) (a b : Fin d) :
    I₂ h (κ a) (κ b) = h a b := by
  let u := adjacentPairLeviPoint (F := F) B hij h
  change (D).leviEmbedding F.Carrier u ((D).index m _) ((D).index m _) = _
  rw [BlockShape.leviEmbedding_apply_same]
  have hm : u m = (adjacentMergedBlockEquiv (F := F) B hij).symm h := Function.update_self _ _ _
  rw [hm]
  rfl

/-- Off the merged square the included matrix has the entries of the identity. -/
theorem pairWindow_entry_outside (h : GeneralLinear d F.Carrier) (x y : Fin N)
    (ho : x ∉ Set.range κ ∨ y ∉ Set.range κ) :
    I₂ h x y = if x = y then 1 else 0 := by
  let u := adjacentPairLeviPoint (F := F) B hij h
  obtain ⟨⟨k, a⟩, rfl⟩ := (D).indexEquiv.surjective x
  obtain ⟨⟨l, b⟩, rfl⟩ := (D).indexEquiv.surjective y
  change (D).leviEmbedding F.Carrier u ((D).index k a) ((D).index l b) =
    if (D).index k a = (D).index l b then 1 else 0
  by_cases hkl : k = l
  · subst l
    change (D).index k a ∉ Set.range κ ∨ (D).index k b ∉ Set.range κ at ho
    simp only [pairWindow_range, blockIndex_index, or_self] at ho
    have hk : u k = 1 := Function.update_of_ne ho _ _
    simp only [BlockShape.leviEmbedding_apply_same, hk, ((D).index k).injective.eq_iff]
    rfl
  · have he : (D).index k a ≠ (D).index l b := fun he => hkl (by
      simpa only [blockIndex_index] using congrArg (blockIndex (D)) he)
    rw [BlockShape.leviEmbedding_apply_ne _ _ _ _ _ hkl, ite_eq_right he]

section Inner
variable (σ : Equiv.Perm (Fin (B.size i + B.size j)))
local notation "v" => (Equiv.Perm.viaFintypeEmbedding σ κ)

private theorem via_blockIndex (a : Fin N) : blockIndex (D) (v a) = blockIndex (D) a := by
  by_cases ha : a ∈ Set.range κ
  · obtain ⟨x, rfl⟩ := ha
    rw [Equiv.Perm.viaFintypeEmbedding_apply_image]
    exact ((pairWindow_range B hij _).mp (Set.mem_range_self _)).trans
      ((pairWindow_range B hij _).mp (Set.mem_range_self _)).symm
  · rw [Equiv.Perm.viaFintypeEmbedding_apply_notMem_range _ _ ha]

private theorem via_reversed_mem {a b : Fin N} (h : (a, b) ∈ reversedPairs v) :
    a ∈ Set.range κ ∧ b ∈ Set.range κ := by
  have he : blockIndex (D) a = blockIndex (D) b := by
    by_contra hn
    have hn' : blockIndex (D) (v b) ≠ blockIndex (D) (v a) := by
      rw [via_blockIndex B hij, via_blockIndex B hij]; exact Ne.symm hn
    have hh : a < b ↔ v b < v a := (mem_reversedPairs.mp h).2
    rw [coordinate_lt_iff_of_blockIndex_ne (D) hn, coordinate_lt_iff_of_blockIndex_ne (D) hn',
      via_blockIndex B hij, via_blockIndex B hij] at hh
    exact (lt_or_gt_of_ne hn).elim (fun l => lt_asymm l (hh.mp l)) (fun l => lt_asymm l (hh.mpr l))
  by_cases ha : a ∈ Set.range κ
  · exact ⟨ha, (pairWindow_range B hij b).mpr (he.symm.trans ((pairWindow_range B hij a).mp ha))⟩
  have hb : b ∉ Set.range κ := fun hb => ha ((pairWindow_range B hij a).mpr
    (he.trans ((pairWindow_range B hij b).mp hb)))
  have hh : a < b ↔ v b < v a := (mem_reversedPairs.mp h).2
  rw [Equiv.Perm.viaFintypeEmbedding_apply_notMem_range _ _ ha,
    Equiv.Perm.viaFintypeEmbedding_apply_notMem_range _ _ hb] at hh
  exact False.elim ((lt_or_gt_of_ne (mem_reversedPairs.mp h).1).elim
    (fun l => lt_asymm l (hh.mp l)) (fun l => lt_asymm l (hh.mpr l)))

private theorem via_reversed_image (a b : Fin d) :
    (κ a, κ b) ∈ reversedPairs v ↔ (a, b) ∈ reversedPairs σ := by
  simp only [mem_reversedPairs, ne_eq, (κ).injective.eq_iff,
    Equiv.Perm.viaFintypeEmbedding_apply_image, (pairWindow_mono B hij).lt_iff_lt]

/-- Reversal of the merged blocks creates no cancellations with any
permutation acting inside the merged slot. -/
theorem pairWindow_length_via :
    permutationInversionCount N ((D).reversePermutation.symm * v) =
      permutationInversionCount N (D).reversePermutation.symm + permutationInversionCount N v := by
  have hd : Disjoint (reversedPairs v) (transportedReversedPairs (D).reversePermutation.symm v) := by
    rw [Finset.disjoint_left]
    rintro ⟨a, b⟩ hv hr
    obtain ⟨ha, hb⟩ := via_reversed_mem B hij σ hv
    have hn := (reversed_long (D) (v a) (v b)).mp (Finset.mem_filter.mp hr).2
    rw [via_blockIndex B hij, via_blockIndex B hij, (pairWindow_range B hij a).mp ha,
      (pairWindow_range B hij b).mp hb] at hn
    exact hn rfl
  have hc := card_reversedPairs_mul_add (D).reversePermutation.symm v
  rw [Finset.disjoint_iff_inter_eq_empty.mp hd, Finset.card_empty, card_reversedPairs,
    card_reversedPairs, card_reversedPairs] at hc
  omega
end Inner

private theorem pairWindow_blockIndex (a : Fin d) :
    blockIndex B (κ a) = if blockIndex (Q) a = 0 then i else j := by
  induction a using Fin.addCases with
  | left a =>
    rw [adjacentMergedEmbedding_first, blockIndex_index, ← Shahidi.twoBlocks_index_first (B.positive i)
      (B.positive j), blockIndex_index, ite_eq_left rfl]
  | right a =>
    rw [adjacentMergedEmbedding_second, blockIndex_index, ← Shahidi.twoBlocks_index_second (B.positive i)
      (B.positive j), blockIndex_index, ite_eq_right (show (1 : Fin 2) ≠ 0 by decide)]

/-- Reversing all blocks is reversal of the merged blocks after reversal
inside the distinguished slot. -/
theorem pairWindow_perm : B.reversePermutation.symm = (D).reversePermutation.symm * w := by
  apply perm_ext_reversed
  intro a b
  rw [reversed_long, mem_reversedPairs_mul, reversed_long, via_blockIndex B hij, via_blockIndex B hij]
  by_cases hr : a ∈ Set.range κ ∧ b ∈ Set.range κ
  · obtain ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩ := hr
    have he (x : Fin d) := (pairWindow_range B hij (κ x)).mp (Set.mem_range_self _)
    rw [he, he, via_reversed_image, reversed_long, pairWindow_blockIndex, pairWindow_blockIndex]
    have hn : i ≠ j := by omega
    generalize blockIndex (Q) a = k
    generalize blockIndex (Q) b = l
    change Fin 2 at k l
    fin_cases k <;> fin_cases l <;> simp [hn, Ne.symm hn]
  · have hv : (a, b) ∉ reversedPairs w := mt (via_reversed_mem B hij _) hr
    have he : blockIndex (D) a = blockIndex (D) b ↔ blockIndex B a = blockIndex B b := by
      rw [pairWindow_range, pairWindow_range] at hr
      rw [BlockShape.blockIndex_adjacentMerge, BlockShape.blockIndex_adjacentMerge,
        BlockShape.adjacentCollapse_eq_iff]
      refine ⟨?_, Or.inl⟩
      rintro (h | h | h)
      · exact h
      all_goals
        exfalso
        apply hr
        rw [BlockShape.blockIndex_adjacentMerge, BlockShape.blockIndex_adjacentMerge]
        simp only [Fin.ext_iff, BlockShape.adjacentCollapse_val, BlockShape.adjacentMergeIndex]
        split_ifs <;> omega
    simp only [hv, ne_eq, he, false_iff, not_not]

private theorem via_rankCast {r r' : ℕ} {C : BlockShape r} {C' : BlockShape r'}
    {e : Fin r ↪ Fin N} {e' : Fin r' ↪ Fin N} (h : r' = r) (hc : C' = C.rankCast h.symm)
    (he : ∀ a, e' a = e (Fin.cast h a)) :
    Equiv.Perm.viaFintypeEmbedding C'.reversePermutation.symm e' =
      Equiv.Perm.viaFintypeEmbedding C.reversePermutation.symm e := by
  subst r'
  subst C'
  have he' : e' = e := Function.Embedding.ext he
  subst e'
  rfl

private theorem index_congr {C C' : BlockShape N} {l : Fin C.length} {l' : Fin C'.length}
    {a : Fin (C.size l)} {b : Fin (C'.size l')} (hc : C' = C) (hl : l'.val = l.val)
    (he : b.val = a.val) : C'.index l' b = C.index l a := by
  subst C'
  obtain rfl : l' = l := Fin.ext hl
  exact congrArg _ (Fin.ext he)

/-- The same outer reversal works for the exchanged shape. -/
theorem pairWindow_perm_swap : (B').reversePermutation.symm = (D).reversePermutation.symm * w' := by
  refine (pairWindow_perm (B') hij).trans (congrArg₂ (· * ·) ?_ ?_)
  · exact congrArg (fun C : BlockShape N => C.reversePermutation.symm) (adjacentMerge_permutedShape B hij)
  · refine via_rankCast (adjacentPairSwapRank B (i := i) (j := j))
      (adjacentPairSwapShape B (i := i) (j := j)) ?_
    intro a
    unfold adjacentMergedEmbedding
    simp only [Function.Embedding.trans_apply, Equiv.toEmbedding_apply, finCongr_apply]
    exact index_congr (adjacentMerge_permutedShape B hij) rfl rfl

theorem pairWindow_length : permutationInversionCount N ((D).reversePermutation.symm * w) =
    permutationInversionCount N (D).reversePermutation.symm + permutationInversionCount N w :=
  pairWindow_length_via B hij _

theorem pairWindow_length_swap : permutationInversionCount N ((D).reversePermutation.symm * w') =
    permutationInversionCount N (D).reversePermutation.symm + permutationInversionCount N w' :=
  pairWindow_length_via B hij _

section Signs
variable (σ : Equiv.Perm (Fin (B.size i + B.size j)))
local notation "v" => (Equiv.Perm.viaFintypeEmbedding σ κ)

private theorem via_exponent (a : Fin d) : titsExponent v (κ a) = titsExponent σ a := by
  unfold titsExponent
  symm
  refine Finset.card_bij (fun b _ => κ b) ?_ ?_ ?_
  · intro b hb
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and,
      Equiv.Perm.viaFintypeEmbedding_apply_image, (pairWindow_mono B hij).lt_iff_lt] using hb
  · exact fun _ _ _ _ he => (κ).injective he
  · intro x hx
    obtain ⟨hl, hr⟩ := (Finset.mem_filter.mp hx).2
    obtain ⟨b, rfl⟩ := (via_reversed_mem B hij σ ((mem_reversedPairs_of_lt hl).mpr hr)).2
    rw [Equiv.Perm.viaFintypeEmbedding_apply_image, Equiv.Perm.viaFintypeEmbedding_apply_image] at hr
    exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (pairWindow_mono B hij).lt_iff_lt.mp hl,
      (pairWindow_mono B hij).lt_iff_lt.mp hr⟩, rfl⟩

private theorem via_exponent_outside (a : Fin N) (ha : a ∉ Set.range κ) : titsExponent v a = 0 := by
  rw [titsExponent, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro b hb
  obtain ⟨hl, hr⟩ := (Finset.mem_filter.mp hb).2
  exact ha (via_reversed_mem B hij σ ((mem_reversedPairs_of_lt hl).mpr hr)).1

private theorem lift_entry {n : ℕ} (s : Equiv.Perm (Fin n)) (a b : Fin n) :
    titsLift F s a b = if s b = a then (-1 : F.Carrier) ^ titsExponent s b else 0 := by
  change ((permutation n F.Carrier s).val * Matrix.diagonal
    (fun x => (-1 : F.Carrier) ^ titsExponent s x)) a b = _
  rw [Matrix.mul_diagonal, permutation_entry]
  simp only [ite_mul, one_mul, zero_mul]

/-- Extending a permutation by the identity outside the merged slot
preserves its signed lift under the Levi embedding. -/
theorem pairWindow_titsLift : titsLift F v = I₂ (titsLift F σ) := by
  apply Matrix.GeneralLinearGroup.ext
  intro a b
  rw [lift_entry]
  by_cases hb : b ∈ Set.range κ
  · obtain ⟨b, rfl⟩ := hb
    rw [Equiv.Perm.viaFintypeEmbedding_apply_image]
    by_cases ha : a ∈ Set.range κ
    · obtain ⟨a, rfl⟩ := ha
      rw [pairWindow_entry, lift_entry, via_exponent]
      simp only [(κ).injective.eq_iff]
    · have hn : κ (σ b) ≠ a := fun he => ha ⟨_, he⟩
      have hn' : a ≠ κ b := fun he => ha ⟨_, he.symm⟩
      rw [ite_eq_right hn, pairWindow_entry_outside F B hij _ _ _ (Or.inl ha), ite_eq_right hn']
  · rw [Equiv.Perm.viaFintypeEmbedding_apply_notMem_range _ _ hb, via_exponent_outside B hij σ b hb,
      pow_zero, pairWindow_entry_outside F B hij _ _ _ (Or.inr hb)]
    simp only [eq_comm (a := b)]
end Signs

/-- Factorization with the source order of the adjacent blocks. -/
theorem pairWindow_long : long F B = long F (D) * I₂ (long F (Q)) := by
  unfold long
  rw [pairWindow_perm B hij, titsLift_mul_of_length_additive F (pairWindow_length B hij),
    pairWindow_titsLift]

/-- Factorization with the exchanged order, using the same outer lift. -/
theorem pairWindow_long_swap : long F (B') = long F (D) * I₂ (long F (Q')) := by
  unfold long
  rw [pairWindow_perm_swap B hij, titsLift_mul_of_length_additive F (pairWindow_length_swap B hij),
    pairWindow_titsLift]

local notation "P" => (Equiv.symm (BlockShape.reversePermutation (D)))

/-- The sign diagonal of the outer lift acts trivially by conjugation on
the merged matrix group. -/
theorem pairWindow_conj (h : GeneralLinear d F.Carrier) :
    long F (D) * I₂ h * (long F (D))⁻¹ =
      permutation N F.Carrier P * I₂ h * (permutation N F.Carrier P)⁻¹ := by
  have hs : titsSign F P * I₂ h * (titsSign F P)⁻¹ = I₂ h := by
    apply Matrix.GeneralLinearGroup.ext
    intro a b
    rw [titsSign_conj_entry]
    by_cases he : blockIndex (D) a = blockIndex (D) b
    · have hpow : titsExponent P a = titsExponent P b :=
        titsExponent_coordinatePerm_eq_of_blockIndex_eq (D) Fin.revPerm he
      rw [hpow, pow_add, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_mul]
    · have ho : a ∉ Set.range κ ∨ b ∉ Set.range κ := by
        rw [pairWindow_range, pairWindow_range]
        exact or_iff_not_imp_left.mpr fun ha hb => he ((not_not.mp ha).trans hb.symm)
      rw [pairWindow_entry_outside F B hij h a b ho, ite_eq_right (fun h => he (congrArg _ h)), mul_zero]
  unfold long titsLift
  rw [mul_inv_rev, mul_assoc _ _ (I₂ h), ← mul_assoc _ (titsSign F P)⁻¹ _,
    mul_assoc _ _ (titsSign F P)⁻¹, hs]

open Whittaker

private theorem reverse_index_val (l : Fin B.length) (x : Fin (B.size l)) :
    (B.reversePermutation.symm (B.index l x)).val = B.reverse.blockOffset l.rev.val + x.val := by
  obtain ⟨k, rfl⟩ := Fin.rev_surjective l
  rw [BlockShape.reversePermutation_symm_index, Fin.rev_rev, BlockShape.val_index_eq_blockOffset]

/-- After outer reversal, the coordinates still form a consecutive interval. -/
theorem pairWindow_reverse_val (a : Fin d) :
    (P (κ a)).val = (D).reverse.blockOffset (m).rev.val + a.val :=
  reverse_index_val (D) m (Fin.cast (adjacentMergedRank B hij).symm a)

private theorem pairWindow_conj_index (h : GeneralLinear d F.Carrier) (x y : Fin N) :
    (long F (D) * I₂ h * (long F (D))⁻¹) (P x) (P y) = I₂ h x y := by
  rw [pairWindow_conj, permutation_conjugate_entry]
  exact congrArg₂ (fun a b => I₂ h a b) ((P).symm_apply_apply x) ((P).symm_apply_apply y)

/-- The outer representative carries the included upper unipotent group
into the ambient upper unipotent group. -/
theorem pairWindow_conj_mem (x : upperUnipotent d F.Carrier) :
    long F (D) * I₂ x.val * (long F (D))⁻¹ ∈ upperUnipotent N F.Carrier := by
  rw [mem_upperUnipotent_iff]
  constructor
  · intro a b hba
    obtain ⟨a, rfl⟩ := (P).surjective a
    obtain ⟨b, rfl⟩ := (P).surjective b
    rw [pairWindow_conj_index]
    by_cases hab : a ∈ Set.range κ ∧ b ∈ Set.range κ
    · obtain ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩ := hab
      rw [pairWindow_entry]
      apply x.property.1
      rw [Fin.lt_def, pairWindow_reverse_val, pairWindow_reverse_val] at hba
      exact Nat.lt_of_add_lt_add_left hba
    · rw [pairWindow_entry_outside F B hij _ a b (not_and_or.mp hab),
        ite_eq_right (fun h => hba.ne' (congrArg _ h))]
  · intro a
    obtain ⟨a, rfl⟩ := (P).surjective a
    rw [pairWindow_conj_index]
    by_cases ha : a ∈ Set.range κ
    · obtain ⟨a, rfl⟩ := ha
      rw [pairWindow_entry]
      exact x.property.2 a
    · rw [pairWindow_entry_outside F B hij _ a a (Or.inl ha), ite_eq_left rfl]

/-- Restriction of the entrywise Whittaker character, valid for any
upper unipotent element of the pair group. -/
theorem pairWindow_character (ψ : AddChar F.Carrier ℂ) (x : upperUnipotent d F.Carrier)
    (hx : long F (D) * I₂ x.val * (long F (D))⁻¹ ∈ upperUnipotent N F.Carrier) :
    entrywiseCharacter ψ N ⟨long F (D) * I₂ x.val * (long F (D))⁻¹, hx⟩ =
      entrywiseCharacter ψ d x := by
  apply Units.ext
  rw [entrywiseCharacter_apply, entrywiseCharacter_apply]
  let f := fun a b : Fin N => if (P b).val = (P a).val + 1 then ψ (I₂ x.val a b) else 1
  have ho (a b : Fin N) (h : a ∉ Set.range κ ∨ b ∉ Set.range κ) : f a b = 1 := by
    unfold f
    split
    · rename_i he
      have hn : a ≠ b := fun heq => by subst b; omega
      rw [pairWindow_entry_outside F B hij _ a b h, ite_eq_right hn]
      simp
    · rfl
  refine Eq.trans (b := ∏ a : Fin N, ∏ b : Fin N, f a b) ?_ ?_
  · rw [← Equiv.prod_comp P (fun a => ∏ b : Fin N,
        if b.val = a.val + 1 then ψ ((long F (D) * I₂ x.val * (long F (D))⁻¹) a b) else 1)]
    apply Finset.prod_congr rfl
    intro a _
    rw [← Equiv.prod_comp P]
    apply Finset.prod_congr rfl
    intro b _
    simp only [f, pairWindow_conj_index]
  · symm
    refine Fintype.prod_of_injective κ (κ).injective _ _ ?_ ?_
    · exact fun a ha => Finset.prod_eq_one fun b _ => ho a b (Or.inl ha)
    intro a
    refine Fintype.prod_of_injective κ (κ).injective _ _ (fun b hb => ho _ b (Or.inr hb)) ?_
    intro b
    simp only [f, pairWindow_reverse_val, pairWindow_entry, Nat.add_assoc, Nat.add_left_cancel_iff]

/-- Include the pair upper unipotent group in the merged slot of the
reversed outer shape by conjugation with the signed outer lift. -/
def pairWindowUpper : upperUnipotent d F.Carrier →* upperUnipotent N F.Carrier :=
  ((MulAut.conj (long F (D))).toMonoidHom.comp
    ((I₂).comp (upperUnipotent d F.Carrier).subtype)).codRestrict
      (upperUnipotent N F.Carrier) (pairWindow_conj_mem F B hij)

@[simp] theorem pairWindowUpper_val (x : upperUnipotent d F.Carrier) :
    (pairWindowUpper F B hij x).val = long F (D) * I₂ x.val * (long F (D))⁻¹ := rfl

@[simp] theorem entrywiseCharacter_pairWindowUpper (ψ : AddChar F.Carrier ℂ)
    (x : upperUnipotent d F.Carrier) :
    entrywiseCharacter ψ N (pairWindowUpper F B hij x) = entrywiseCharacter ψ d x :=
  pairWindow_character F B hij ψ x (pairWindow_conj_mem F B hij x)

end Langlands.Endoscopy.GenericIntertwining.BlockLine
