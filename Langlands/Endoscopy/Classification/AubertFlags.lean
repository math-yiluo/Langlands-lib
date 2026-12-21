import Langlands.Endoscopy.Classification.EndoscopicWeylSigns
import Langlands.Endoscopy.Classification.LocalPrincipalSigns
import Langlands.Representation.Geometric.BlockShapeCutCounts

/-! # Common flag coordinates for the two Aubert comparisons -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open GeneralLinear TwistedAubert Finset
open scoped Classical

namespace EndoscopicWeyl
variable {r : ℕ}

/-- Complete the block list with a positive final block. -/
def completeBlocks (a : Parabolic r) : Composition (r + 1) where
  blocks := a.val ++ [r + 1 - a.val.sum]
  blocks_pos := by
    intro k hk
    have ha := mem_levis.mp a.property
    rcases List.mem_append.mp hk with hk | hk
    · exact ha.1 k hk
    · rw [List.mem_singleton.mp hk]
      omega
  blocks_sum := by
    have ha := (mem_levis.mp a.property).2
    simp only [List.sum_append, List.sum_singleton]
    omega

private theorem last_exists (c : Composition (r + 1)) : c.blocks ≠ [] := by
  intro h
  have := c.blocks_sum
  simp [h] at this

private theorem sum_last (c : Composition (r + 1)) :
    c.blocks.dropLast.sum + c.blocks.getLast (last_exists c) = r + 1 := by
  simpa only [List.sum_append, List.sum_singleton] using
    (congrArg List.sum (List.dropLast_append_getLast (last_exists c))).trans c.blocks_sum

/-- Recover the flag by dropping the final block. -/
def blockEquiv (r : ℕ) : Parabolic r ≃ Composition (r + 1) where
  toFun := completeBlocks
  invFun c := ⟨c.blocks.dropLast, mem_levis.mpr (by
    refine ⟨fun k hk => c.blocks_pos (List.dropLast_subset _ hk), ?_⟩
    have := sum_last c
    have := c.blocks_pos (List.getLast_mem (last_exists c))
    omega)⟩
  left_inv a := by
    apply Subtype.ext
    simp [completeBlocks]
  right_inv c := by
    apply Composition.ext
    change c.blocks.dropLast ++ [r + 1 - c.blocks.dropLast.sum] = c.blocks
    have hh := sum_last c
    rw [show r + 1 - c.blocks.dropLast.sum = c.blocks.getLast (last_exists c) by omega]
    exact List.dropLast_append_getLast _

/-- Zero-based interior positions, i.e. the partial sums minus one. -/
def positions (r : ℕ) : Parabolic r ≃ Finset (Fin r) :=
  ((blockEquiv r).trans (BlockShape.compositionEquiv (r + 1)).symm).trans
    (BlockShape.cutEquiv (r + 1))

theorem positions_card (a : Parabolic r) : (positions r a).card = a.val.length := by
  change (BlockShape.ofComposition (completeBlocks a)).cuts.card = _
  rw [BlockShape.cuts_card]
  change (a.val ++ [r + 1 - a.val.sum]).length - 1 = _
  simp

end EndoscopicWeyl

namespace PrincipalCuts
universe u
variable {Q : Type u} (G : Index Q)

/-- At the nonsplit even endpoint the middle cut is excluded. -/
def excludeMiddle : Prop :=
  match G with
  | .evenO _ (some _) _ => True
  | _ => False

def width : ℕ := if excludeMiddle G then (G.degree - 1) / 2 else G.degree / 2

private theorem admissible (j : Fin (G.degree - 1)) :
    j.val < width G ↔ j ≤ roots G.degree j ∧
      (excludeMiddle G → j ≠ roots G.degree j) := by
  simp only [width, roots, Fin.revPerm_apply, Fin.le_def, Ne, Fin.ext_iff, Fin.val_rev]
  split <;> grind

private theorem small (j : Fin (width G)) : j.val < G.degree - 1 := by
  have ht := j.isLt
  unfold width at ht
  split at ht <;> omega

def lower : Fin (width G) ↪ Fin (G.degree - 1) where
  toFun j := ⟨j.val, small G j⟩
  inj' := fun _ _ h => Fin.ext (congrArg (@Fin.val (G.degree - 1)) h)

private theorem lower_le (j : Fin (width G)) :
    lower G j ≤ roots G.degree (lower G j) :=
  ((admissible G _).mp j.isLt).1

private theorem reflect_mem {N : ℕ} (t : Cuts N) (j : Fin (N - 1)) :
    j ∈ reflect t ↔ roots N j ∈ t := by
  simp only [reflect, mem_map, Equiv.coe_toEmbedding, roots, Fin.revPerm_apply]
  exact ⟨fun ⟨k, hk, h⟩ => h ▸ (by simpa using hk : k.rev.rev ∈ t),
    fun h => ⟨j.rev, h, Fin.rev_rev _⟩⟩

theorem standard_iff (h : ∀ n, G ≠ Index.splitEven n) (q : Label G) :
    q ∈ standard G ↔ reflect q.1 = q.1 ∧ q.2 = false ∧
      ∀ j ∈ q.1, j ≤ roots G.degree j → j.val < width G := by
  have hm : ¬merged G q.1 := fun a => h _ a.1.choose_spec
  have hw : q.2 ∈ weyl G q.1 ↔ q.2 = false ∧ (excludeMiddle G → ¬middle q.1) := by
    by_cases ht : middle q.1
    · simp only [weyl, ite_eq_left ht]
      cases G with
      | evenO n η valid =>
        cases η with
        | none => exact (h n rfl).elim
        | some _ => simp [excludeMiddle, ht]
      | _ => simp [excludeMiddle, ht]
    · simp [weyl, ht]
  rw [standard, Finset.mem_filter, hw]
  constructor
  · rintro ⟨_, ht, ⟨hb, hn⟩, _⟩
    exact ⟨ht, hb, fun j hj hj' =>
      (admissible G j).mpr ⟨hj', fun hx he => hn hx ⟨j, hj, he⟩⟩⟩
  · rintro ⟨ht, hb, hl⟩
    refine ⟨mem_univ _, ht, ⟨hb, ?_⟩, fun a => hm a.1⟩
    rintro hx ⟨j, hj, he⟩
    exact ((admissible G j).mp (hl j hj he.le)).2 hx he

def mirror (t : Finset (Fin (width G))) : Cuts G.degree :=
  t.map (lower G) ∪ reflect (t.map (lower G))

private theorem rev_rev {n : ℕ} (j : Fin (n - 1)) :
    roots n (roots n j) = j := Fin.rev_rev j

theorem stable_mirror (t : Finset (Fin (width G))) : reflect (mirror G t) = mirror G t := by
  ext j
  simp only [reflect_mem, mirror, mem_union, rev_rev, or_comm]

theorem half_mirror (t : Finset (Fin (width G))) :
    (mirror G t).filter (fun j => j ≤ roots G.degree j) = t.map (lower G) := by
  ext j
  rw [mem_filter, mirror, mem_union, reflect_mem]
  constructor
  · rintro ⟨hj | hj, hle⟩
    · exact hj
    obtain ⟨i, hi, he⟩ := mem_map.mp hj
    have h := lower_le G i
    rw [he, rev_rev] at h
    exact (le_antisymm hle h).symm ▸ hj
  · intro hj
    refine ⟨Or.inl hj, ?_⟩
    obtain ⟨i, _, rfl⟩ := mem_map.mp hj
    exact lower_le G i

theorem mirror_standard (h : ∀ n, G ≠ Index.splitEven n) (t : Finset (Fin (width G))) :
    (mirror G t, false) ∈ standard G := by
  refine (standard_iff G h _).mpr ⟨stable_mirror G t, rfl, ?_⟩
  intro j hj hle
  have hj' : j ∈ t.map (lower G) := by
    rw [← half_mirror]
    exact mem_filter.mpr ⟨hj, hle⟩
  obtain ⟨i, _, rfl⟩ := mem_map.mp hj'
  exact i.isLt

private theorem half_ext {N : ℕ} (s t : Cuts N) (hs : reflect s = s) (ht : reflect t = t)
    (hl : ∀ j, j ≤ roots N j → (j ∈ s ↔ j ∈ t)) : s = t := by
  ext j
  rcases le_total j (roots N j) with h | h
  · exact hl j h
  rw [← hs, ← ht, reflect_mem, reflect_mem]
  apply hl
  rwa [rev_rev]

def half (s : Cuts G.degree) : Finset (Fin (width G)) :=
  Finset.univ.filter fun i => lower G i ∈ s

theorem half_of_mirror (t : Finset (Fin (width G))) : half G (mirror G t) = t := by
  ext i
  rw [half, mem_filter, and_iff_right (mem_univ _)]
  have hi := lower_le G i
  simpa only [mem_filter, hi, and_true, Finset.mem_map'] using
    (Finset.ext_iff.mp (half_mirror G t) (lower G i))

theorem mirror_half_of_stable (s : Cuts G.degree) (hs : reflect s = s)
    (hl : ∀ j ∈ s, j ≤ roots G.degree j → j.val < width G) :
    mirror G (half G s) = s := by
  refine half_ext _ _ (stable_mirror G _) hs (fun j hj => ?_)
  have eq := Finset.ext_iff.mp (half_mirror G (half G s)) j
  rw [mem_filter, and_iff_left hj, mem_map] at eq
  rw [eq]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact (mem_filter.mp hi).2
  · intro hq
    exact ⟨⟨j.val, hl j hq hj⟩, mem_filter.mpr ⟨mem_univ _, hq⟩, rfl⟩

theorem mirror_of_half (h : ∀ n, G ≠ Index.splitEven n) (q : ↥(standard G)) :
    mirror G (half G q.val.1) = q.val.1 := by
  obtain ⟨hs, _, hl⟩ := (standard_iff G h _).mp q.property
  exact mirror_half_of_stable G _ hs hl

theorem rank_mirror (t : Finset (Fin (width G))) : rank (mirror G t) = t.card := by
  rw [rank, half_mirror, card_map]

/-- The principal labels for families without the split even orientation. -/
def standardEquiv (h : ∀ n, G ≠ Index.splitEven n) :
    Finset (Fin (width G)) ≃ ↥(standard G) where
  toFun t := ⟨(mirror G t, false), mirror_standard G h t⟩
  invFun q := half G q.val.1
  left_inv := half_of_mirror G
  right_inv q := Subtype.ext (Prod.ext (mirror_of_half G h q)
    ((standard_iff G h _).mp q.property).2.1.symm)

def flagEquiv (h : ∀ n, G ≠ Index.splitEven n) :
    EndoscopicWeyl.Parabolic (width G) ≃ ↥(standard G) :=
  (EndoscopicWeyl.positions (width G)).trans (standardEquiv G h)

theorem flagEquiv_rank (h : ∀ n, G ≠ Index.splitEven n)
    (a : EndoscopicWeyl.Parabolic (width G)) :
    a.val.length = splitRank G (flagEquiv G h a).val := by
  have hm (s : Cuts G.degree) : ¬merged G s := fun h' => h _ h'.1.choose_spec
  rw [splitRank, ite_eq_right (hm _), Nat.add_zero]
  change _ = rank (mirror G (EndoscopicWeyl.positions (width G) a))
  rw [rank_mirror, EndoscopicWeyl.positions_card]

end PrincipalCuts
end Langlands.Endoscopy.Classification
