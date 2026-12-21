import Langlands.Endoscopy.Classification.AubertFlags
import Langlands.Endoscopy.Classification.OrderedPacketSigns
import Langlands.Endoscopy.Classification.LocalAubertCommon

/-! # Oriented block coordinates for the connected Aubert sum -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open GeneralLinear TwistedAubert Finset
open scoped Classical

namespace EndoscopicWeyl
variable {r : ℕ}

def backwards (a : Parabolic r) : Parabolic r :=
  ⟨a.val.reverse, mem_levis.mpr (by
    simpa using mem_levis.mp a.property)⟩

theorem backwards_twice (a : Parabolic r) : backwards (backwards a) = a :=
  Subtype.ext (List.reverse_reverse _)

theorem mem_positions (a : Parabolic r) (i : Fin r) :
    i ∈ positions r a ↔ ∃ k ≤ a.val.length, (a.val.take k).sum = i.val + 1 := by
  change i ∈ (BlockShape.ofComposition (completeBlocks a)).cuts ↔ _
  rw [BlockShape.mem_cuts_iff, BlockShape.toComposition_ofComposition,
    Composition.boundaries, mem_map]
  constructor
  · rintro ⟨k, _, hk⟩
    have hk' : (completeBlocks a).sizeUpTo k = i.val + 1 :=
      congrArg (@Fin.val (r + 1 + 1)) hk
    have hn : k.val < (completeBlocks a).length := by
      by_contra! h
      have he : k.val = (completeBlocks a).length := by omega
      rw [he, Composition.sizeUpTo_length] at hk'
      omega
    change k.val < (a.val ++ [_]).length at hn
    simp only [List.length_append, List.length_singleton, Nat.lt_succ_iff] at hn
    change ((a.val ++ [r + 1 - a.val.sum]).take k.val).sum = _ at hk'
    rw [List.take_append_of_le_length hn] at hk'
    exact ⟨_, hn, hk'⟩
  · rintro ⟨k, hk, he⟩
    have ht : k < (completeBlocks a).length + 1 := by
      change k < (a.val ++ [r + 1 - a.val.sum]).length + 1
      simp only [List.length_append, List.length_singleton]
      omega
    refine ⟨⟨k, ht⟩, mem_univ _, Fin.ext ?_⟩
    change ((a.val ++ [r + 1 - a.val.sum]).take k).sum = i.val + 1
    rwa [List.take_append_of_le_length hk]

theorem positions_bound (a : Parabolic r) (i : Fin r)
    (h : i ∈ positions r (backwards a)) :
    i.val + 1 = a.val.sum ∨ i.val + 1 + a.val.headD 0 ≤ a.val.sum := by
  obtain ⟨k, hk, he⟩ := (mem_positions _ _).mp h
  change k ≤ a.val.reverse.length at hk
  change (a.val.reverse.take k).sum = i.val + 1 at he
  rcases eq_or_lt_of_le hk with h | h
  · left
    rw [h, List.take_length, List.sum_reverse] at he
    exact he.symm
  · right
    cases ha : a.val with
    | nil => simp [ha] at h
    | cons n l =>
      simp only [ha, List.length_reverse, List.length_cons, Nat.lt_succ_iff] at h
      rw [ha, List.reverse_cons, List.take_append_of_le_length
        (by simpa using h : k ≤ l.reverse.length)] at he
      have hu := List.monotone_sum_take l.reverse (show k ≤ l.reverse.length by simpa using h)
      dsimp only at hu
      rw [List.take_length, List.sum_reverse, he] at hu
      simp only [List.sum_cons, List.headD_cons]
      omega

theorem positions_last (a : Parabolic r) (i : Fin r) (h : i.val + 1 = a.val.sum) :
    i ∈ positions r (backwards a) := by
  refine (mem_positions _ _).mpr ⟨_, le_rfl, ?_⟩
  rw [List.take_length]
  exact (List.sum_reverse _).trans h.symm

theorem positions_penult (a : Parabolic r) (i : Fin r)
    (h : i.val + 2 = a.val.sum) (hh : a.val.headD 0 = 1) :
    i ∈ positions r (backwards a) := by
  rw [mem_positions]
  change ∃ k ≤ a.val.reverse.length, (a.val.reverse.take k).sum = _
  cases ha : a.val with
  | nil => simp [ha] at hh
  | cons n l =>
    simp only [ha, List.sum_cons, List.headD_cons] at h hh
    rw [List.reverse_cons]
    refine ⟨l.reverse.length, by simp, ?_⟩
    rw [List.take_append_of_le_length le_rfl, List.take_length, List.sum_reverse]
    omega

namespace Oriented

/-- Omit a residual split plane from the list and record orientations only
for maximal flags without a terminal singleton. -/
abbrev Short (r : ℕ) := {b : EndoscopicWeyl.Parabolic r × Bool //
  (b.1.val.sum = r → b.1.val.headD 0 ≠ 1) ∧
  (b.2 = true → b.1.val.sum = r ∧ 1 < b.1.val.headD 0)}

theorem split_mem (p : List ℕ × Bool) :
    p ∈ parabolics true r ↔ p.1 ∈ levis r ∧ p.1.sum + 1 ≠ r ∧
      (p.2 = true → p.1.sum = r ∧ 1 < p.1.headD 0) := by
  simp [parabolics]

def trim (a : Parabolic true r) : Short r :=
  if h : a.val.1.sum = r ∧ a.val.1.headD 0 = 1 then
    ⟨(⟨a.val.1.tail, by
      have hm := mem_levis.mp ((split_mem _).mp a.property).1
      refine mem_levis.mpr ⟨fun k hk => hm.1 _ (List.mem_of_mem_tail hk), ?_⟩
      have := hm.2
      cases he : a.val.1 with
      | nil => simp
      | cons n l =>
        rw [he, List.sum_cons] at this
        simp only [List.tail_cons]
        omega⟩, false), by
      change (a.val.1.tail.sum = r → a.val.1.tail.headD 0 ≠ 1) ∧ (false = true → _)
      refine ⟨?_, by simp⟩
      cases he : a.val.1 with
      | nil => simp [he] at h
      | cons n l =>
        simp only [he, List.sum_cons, List.headD_cons] at h
        intro ht
        simp only [List.tail_cons] at ht
        omega⟩
  else
    ⟨(⟨a.val.1, ((split_mem _).mp a.property).1⟩, a.val.2),
      fun he h' => h ⟨he,h'⟩, ((split_mem _).mp a.property).2.2⟩

def extend (b : Short r) : Parabolic true r :=
  if h : b.val.1.val.sum + 1 = r then
    ⟨(1 :: b.val.1.val, false), (split_mem _).mpr (by
      have hb := (mem_levis.mp b.val.1.property).1
      simp only [mem_levis, List.mem_cons, List.sum_cons]
      refine ⟨⟨?_, by omega⟩, by omega, by simp⟩
      rintro k (rfl | hk)
      · exact Nat.zero_lt_one
      · exact hb _ hk)⟩
  else
    ⟨(b.val.1.val, b.val.2), (split_mem _).mpr ⟨b.val.1.property, h, b.property.2⟩⟩

theorem extend_trim (a : Parabolic true r) : extend (trim a) = a := by
  have ha := (split_mem _).mp a.property
  apply Subtype.ext
  unfold trim
  split
  · next h =>
    have he : a.val.1 = 1 :: a.val.1.tail := by
      cases hq : a.val.1 with
      | nil => simp [hq] at h
      | cons n l =>
        simp only [hq, List.headD_cons] at h
        rw [h.2]
        rfl
    have hs : a.val.1.tail.sum + 1 = r := by
      have hh := congrArg List.sum he
      rw [List.sum_cons] at hh
      omega
    have hf : a.val.2 = false := by
      by_contra! hn
      have := (ha.2.2 (by simpa using hn)).2
      omega
    rw [extend, dite_eq_left hs]
    exact Prod.ext he.symm hf.symm
  · rw [extend, dite_eq_right ha.2.1]

theorem trim_extend (b : Short r) : trim (extend b) = b := by
  apply Subtype.ext
  unfold extend
  split
  · next h =>
    have hf : b.val.2 = false := by
      by_contra! hn
      have := (b.property.2 (by simpa using hn)).1
      omega
    have ht : (1 :: b.val.1.val).sum = r ∧ (1 :: b.val.1.val).headD 0 = 1 := by
      rw [List.sum_cons]
      exact ⟨by omega,rfl⟩
    rw [trim, dite_eq_left ht]
    exact Prod.ext (Subtype.ext rfl) hf.symm
  · have ht : ¬(b.val.1.val.sum = r ∧ b.val.1.val.headD 0 = 1) :=
      fun h => b.property.1 h.1 h.2
    rw [trim, dite_eq_right ht]

def shortEquiv (r : ℕ) : Parabolic true r ≃ Short r :=
  ⟨trim, extend, extend_trim, trim_extend⟩

theorem extend_length (b : Short r) :
    (extend b).val.1.length = b.val.1.val.length + if b.val.1.val.sum + 1 = r then 1 else 0 := by
  unfold extend
  split <;> simp_all

theorem plain_mem (p : List ℕ × Bool) :
    p ∈ parabolics false r ↔ p.1 ∈ levis r ∧ p.2 = false := by
  cases p with
  | mk a b => cases b <;> simp [parabolics]

/-- At a non-D index, forget the forced false bit and reverse the blocks. -/
def plainEquiv (r : ℕ) : Parabolic false r ≃ EndoscopicWeyl.Parabolic r where
  toFun a := backwards ⟨a.val.1, ((plain_mem _).mp a.property).1⟩
  invFun b := ⟨((backwards b).val, false), (plain_mem _).mpr ⟨(backwards b).property, rfl⟩⟩
  left_inv a := by
    apply Subtype.ext
    exact Prod.ext (List.reverse_reverse _) ((plain_mem _).mp a.property).2.symm
  right_inv := backwards_twice

theorem plainEquiv_length (a : Parabolic false r) :
    a.val.1.length = (plainEquiv r a).val.length :=
  List.length_reverse.symm

end Oriented
end EndoscopicWeyl

namespace PrincipalCuts
open EndoscopicWeyl
universe u
variable {Q : Type u} (G : Index Q)

theorem width_split (n : ℕ) : width (Index.splitEven (Q := Q) n) = n := by
  simp [width, excludeMiddle, Index.splitEven, Index.degree]

variable (hs : ∃ n, G = Index.splitEven n)

include hs in
private theorem deg : G.degree = 2 * width G := by
  obtain ⟨n, rfl⟩ := hs
  rw [width_split]
  rfl

private theorem near_lower (t : Finset (Fin (width G))) (j : Fin (G.degree - 1))
    (hj : j ∈ mirror G t) (hle : j ≤ roots G.degree j) :
    ∃ i ∈ t, lower G i = j := by
  apply mem_map.mp
  rw [← half_mirror]
  exact mem_filter.mpr ⟨hj, hle⟩

private theorem lower_val (i : Fin (width G)) : (lower G i).val = i.val := rfl

include hs in
private theorem center_iff (t : Finset (Fin (width G))) :
    middle (mirror G t) ↔ ∃ i ∈ t, i.val + 1 = width G := by
  have hd := deg G hs
  constructor
  · rintro ⟨j, hj, he⟩
    obtain ⟨i, hi, rfl⟩ := near_lower G _ _ hj he.le
    refine ⟨i, hi, ?_⟩
    simp only [roots, Fin.revPerm_apply, Fin.ext_iff, Fin.val_rev, lower_val] at he
    omega
  · rintro ⟨i, hi, he⟩
    refine ⟨lower G i, mem_union_left _ (mem_map_of_mem _ hi), ?_⟩
    simp only [roots, Fin.revPerm_apply, Fin.ext_iff, Fin.val_rev, lower_val]
    omega

include hs in
private theorem merge_iff (t : Finset (Fin (width G))) :
    merged G (mirror G t) ↔ width G = 1 ∨ ∃ i ∈ t, i.val + 2 = width G := by
  have hd := deg G hs
  constructor
  · rintro ⟨_, he | ⟨j, hj, he⟩⟩
    · exact Or.inl (by omega)
    obtain ⟨i, hi, rfl⟩ := near_lower G _ _ hj (Fin.le_def.mpr (by omega))
    refine Or.inr ⟨i, hi, ?_⟩
    simp only [roots, Fin.revPerm_apply, Fin.val_rev, lower_val] at he
    omega
  · intro h
    have hp : 0 < width G := by
      rcases h with h | ⟨i, _, h⟩ <;> omega
    constructor
    · obtain ⟨n, rfl⟩ := hs
      rw [width_split] at hp
      exact ⟨n - 1, by rw [Nat.sub_add_cancel hp]⟩
    rcases h with h | ⟨i, hi, he⟩
    · exact Or.inl (by omega)
    refine Or.inr ⟨lower G i, mem_union_left _ (mem_map_of_mem _ hi), ?_⟩
    simp only [roots, Fin.revPerm_apply, Fin.val_rev, lower_val]
    omega

def flagCuts (a : Parabolic (width G)) : Cuts G.degree :=
  mirror G (positions (width G) (backwards a))

include hs in
theorem flag_middle (a : Parabolic (width G)) :
    middle (flagCuts G a) ↔ 0 < width G ∧ a.val.sum = width G := by
  rw [flagCuts, center_iff G hs]
  constructor
  · rintro ⟨i, hi, he⟩
    have := positions_bound a i hi
    have := (mem_levis.mp a.property).2
    omega
  · rintro ⟨hp, ha⟩
    exact ⟨⟨width G - 1, by omega⟩, positions_last a _ (by simp; omega), by simp; omega⟩

include hs in
theorem flag_merged (a : Parabolic (width G)) :
    merged G (flagCuts G a) ↔ a.val.sum + 1 = width G ∨
      a.val.sum = width G ∧ a.val.headD 0 = 1 := by
  rw [flagCuts, merge_iff G hs]
  have hb := mem_levis.mp a.property
  have hp : a.val.sum ≠ 0 → 0 < a.val.headD 0 := by
    cases he : a.val with
    | nil => simp
    | cons n l => exact fun _ => hb.1 n (by simp [he])
  have hl : a.val.headD 0 ≤ a.val.sum := by
    cases a.val <;> simp
  constructor
  · rintro (h | ⟨i, hi, h⟩)
    · omega
    have := positions_bound a i hi
    omega
  · rintro (h | ⟨h, he⟩)
    · by_cases h1 : width G = 1
      · exact Or.inl h1
      exact Or.inr ⟨⟨width G - 2, by omega⟩, positions_last a _ (by simp; omega), by simp; omega⟩
    · by_cases h1 : width G = 1
      · exact Or.inl h1
      exact Or.inr ⟨⟨width G - 2, by omega⟩,
        positions_penult a _ (by simp; omega) he, by simp; omega⟩

theorem flagCuts_injective : Function.Injective (flagCuts G) := by
  intro a b hab
  have h := congrArg (half G) hab
  simp only [flagCuts, half_of_mirror, Equiv.apply_eq_iff_eq] at h
  exact (backwards_twice a).symm.trans ((congrArg backwards h).trans (backwards_twice b))

include hs in
theorem flagCuts_exists (s : Cuts G.degree) (h : reflect s = s) :
    ∃ a : Parabolic (width G), flagCuts G a = s := by
  refine ⟨backwards ((positions (width G)).symm (half G s)), ?_⟩
  rw [flagCuts, backwards_twice, Equiv.apply_symm_apply]
  refine mirror_half_of_stable G _ h (fun j _ hj => ?_)
  have := deg G hs
  simp only [Fin.le_def, roots, Fin.revPerm_apply, Fin.val_rev] at hj
  omega

include hs in
theorem flag_standard (a : Parabolic (width G)) (b : Bool) :
    (flagCuts G a, b) ∈ standard G ↔
      (a.val.sum = width G → a.val.headD 0 ≠ 1) ∧
      (b = true → a.val.sum = width G ∧ 1 < a.val.headD 0) := by
  have hw : b ∈ weyl G (flagCuts G a) ↔ (b = true → middle (flagCuts G a)) := by
    obtain ⟨n, rfl⟩ := hs
    unfold weyl
    split <;> cases b <;> simp_all [Index.splitEven]
  have ht : a.val.headD 0 ≤ a.val.sum := by cases a.val <;> simp
  have hp : a.val.sum ≠ 0 → 0 < a.val.headD 0 := by
    cases he : a.val with
    | nil => simp
    | cons n l => exact fun _ => (mem_levis.mp a.property).1 n (by simp [he])
  rw [standard, Finset.mem_filter, and_iff_right (mem_univ _)]
  change reflect (flagCuts G a) = flagCuts G a ∧ b ∈ weyl G (flagCuts G a) ∧
    ¬(merged G (flagCuts G a) ∧ middle (flagCuts G a)) ↔ _
  have hstab : reflect (flagCuts G a) = flagCuts G a := stable_mirror G _
  rw [and_iff_right hstab, hw, flag_merged G hs, flag_middle G hs]
  constructor
  · rintro ⟨hb, hn⟩
    have h1 : a.val.sum = width G → a.val.headD 0 ≠ 1 :=
      fun he hu => hn ⟨Or.inr ⟨he, hu⟩, by omega, he⟩
    refine ⟨h1, fun h => ?_⟩
    obtain ⟨hpos, he⟩ := hb h
    exact ⟨he, by omega⟩
  · rintro ⟨hn, hb⟩
    refine ⟨fun h => ?_, ?_⟩
    · obtain ⟨he, hh⟩ := hb h
      exact ⟨by omega, he⟩
    · rintro ⟨h | ⟨h, hi⟩, _, he⟩
      · omega
      · exact hn h hi

def shortLabel (hs : ∃ n, G = Index.splitEven n) (b : Oriented.Short (width G)) :
    ↥(standard G) :=
  ⟨(flagCuts G b.val.1, b.val.2), (flag_standard G hs _ _).mpr b.property⟩

include hs in
theorem shortLabel_bijective : Function.Bijective (shortLabel G hs) := by
  constructor
  · intro a b he
    have hv := congrArg Subtype.val he
    exact Subtype.ext (Prod.ext (flagCuts_injective G (congrArg Prod.fst hv))
      (congrArg (@Prod.snd (Cuts G.degree) Bool) hv))
  · rintro ⟨⟨s, b⟩, h⟩
    have ht : reflect s = s := (Finset.mem_filter.mp h).2.1
    obtain ⟨a, rfl⟩ := flagCuts_exists G hs s ht
    exact ⟨⟨(a, b), (flag_standard G hs _ _).mp h⟩, rfl⟩

def orientedEquiv (hs : ∃ n, G = Index.splitEven n) :
    Oriented.Parabolic true (width G) ≃ ↥(standard G) :=
  (Oriented.shortEquiv _).trans (Equiv.ofBijective _ (shortLabel_bijective G hs))

include hs in
theorem orientedEquiv_rank (a : Oriented.Parabolic true (width G)) :
    a.val.1.length = splitRank G (orientedEquiv G hs a).val := by
  obtain ⟨b, rfl⟩ := (Oriented.shortEquiv (width G)).symm.surjective a
  rw [orientedEquiv, Equiv.trans_apply, Equiv.apply_symm_apply]
  change (Oriented.extend b).val.1.length = rank (flagCuts G b.val.1) +
    if merged G (flagCuts G b.val.1) then 1 else 0
  have hn : ¬(b.val.1.val.sum = width G ∧ b.val.1.val.headD 0 = 1) :=
    fun h => b.property.1 h.1 h.2
  rw [Oriented.extend_length, flag_merged G hs, or_iff_left hn, flagCuts,
    rank_mirror, positions_card]
  simp only [backwards, List.length_reverse]
  split_ifs <;> rfl

theorem width_row : width G = G.rowRank false := by
  cases G with
  | evenO n η _ =>
    cases η <;> simp [width, excludeMiddle, Index.degree, Index.rowRank]
    omega
  | _ => simp [width, excludeMiddle, Index.rowRank]

theorem rowD_iff : G.rowD false = true ↔ ∃ n, G = Index.splitEven n := by
  constructor
  · cases G with
    | evenO n η _ =>
      cases η with
      | none => exact fun _ => ⟨n, rfl⟩
      | some _ => simp [Index.rowD]
    | _ => simp [Index.rowD]
  · rintro ⟨n, rfl⟩
    rfl

/-- The connected packet row and the principal labels index the same signed sum. -/
def rowEquiv (d : Bool) (r : ℕ) (hd : d = G.rowD false) (hr : r = G.rowRank false) :
    {e : Oriented.Parabolic d r ≃ ↥(standard G) //
      ∀ a, a.val.1.length = splitRank G (e a).val} := by
  rw [← width_row] at hr
  subst r
  cases d with
  | true =>
    have h := (rowD_iff G).mp hd.symm
    exact ⟨orientedEquiv G h, orientedEquiv_rank G h⟩
  | false =>
    have h : ∀ n, G ≠ Index.splitEven n := by
      intro n hn
      exact Bool.false_ne_true (hd.trans ((rowD_iff G).mpr ⟨n, hn⟩))
    exact ⟨(Oriented.plainEquiv _).trans (flagEquiv G h),
      fun a => (Oriented.plainEquiv_length a).trans (flagEquiv_rank G h _)⟩

end PrincipalCuts

namespace PacketTable
open PrincipalCuts BaseChange
universe u v w i g r o a b d

variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {x : Key K} {z : B.Swap x} {p : ℕ} [Fact p.Prime] {E : PadicField.{b} p}
    {H : E.TopologicalData} {Y : GLComparison.{u,v,w,i,g,r,o,a,b,d} D z H}

namespace Transfers.OrderedCuts
def principalLabels (Z : D.OrderedCuts x 0) (e : Z.rows.Relabel (D.packetRows x 0)) :
    {l : Z.P ≃ ↥(standard x.G) //
    ∀ j, Z.ambient.rank j = splitRank x.G (l j).val} := by
  have ht : decide (0 ∉ (B.P x).family.plus) = false := by
    simp [(B.P x).family.plus.zero_mem]
  let L := rowEquiv x.G _ _ (congrArg x.G.rowD ht) (congrArg x.G.rowRank ht)
  exact ⟨e.source.trans L.val,
    fun j => (Z.ambientRank j).symm.trans ((e.ambient j).trans (L.property _))⟩

end Transfers.OrderedCuts

theorem GLComparison.PrincipalData.normalized_of_packetRows (A : Y.PrincipalData)
    (M : B.Models) {J : B.Duality} (hJ : J = B.duality M)
    (Z : D.OrderedCuts x 0) (hi : M.Induction x 0 Z.ambient)
    (e : Z.rows.Relabel (D.packetRows x 0))
    (he : ∀ j, Z.ambient.SameParabolic (B.acting_zero x) j
      (A.ordinary ((Z.principalLabels e).val j).val)) :
    A.Normalized J :=
  A.normalized_of_induction M hJ Z.ambient hi (Z.principalLabels e).val
    (Z.principalLabels e).property he

end PacketTable
end Langlands.Endoscopy.Classification
