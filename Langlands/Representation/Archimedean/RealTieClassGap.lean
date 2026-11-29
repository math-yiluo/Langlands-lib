import Langlands.Representation.Archimedean.RealTieClasses
import Langlands.Representation.Archimedean.RealLeviBump
import Mathlib.Data.List.TakeDrop

/-! # Inserting a gap in the weights of a Levi tie partition -/

noncomputable section

open Langlands.LocalFactor.Archimedean

namespace Langlands.Archimedean

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open RealLeviChart RealLeviSlices RealLeviBump

namespace RealTieClassGap

private def pad {α : Type*} (L : List (List α)) (j m : ℕ) : List (List α) :=
  (L.take j ++ List.replicate m []) ++ L.drop j

private theorem length_pad {α : Type*} (L : List (List α)) (j m : ℕ) :
    (pad L j m).length = L.length + m := by
  simp only [pad, List.length_append, List.length_take, List.length_replicate, List.length_drop]
  omega

private theorem flatten_pad {α : Type*} (L : List (List α)) (j m : ℕ) :
    (pad L j m).flatten = L.flatten := by
  have hnil : (List.replicate m ([] : List α)).flatten = [] := by
    induction m with
    | zero => rfl
    | succ m ih => simp [List.replicate_succ, ih]
  rw [pad, List.flatten_append, List.flatten_append, hnil, List.append_nil,
    ← List.flatten_append, List.take_append_drop]

private def shiftedIndex {c : ℕ} (j : Fin c) (m : ℕ) (i : Fin c) : Fin (c + m) :=
  ⟨if i < j then i.val else i.val + m, by split <;> omega⟩

private theorem shiftedIndex_strictMono {c : ℕ} (j : Fin c) (m : ℕ) :
    StrictMono (shiftedIndex j m) := by
  intro i k hik
  change (if i < j then i.val else i.val + m) < (if k < j then k.val else k.val + m)
  split <;> split <;> omega

private def paddedClasses {c : ℕ} (dss : Fin c → List RealBlock) (j : Fin c) (m : ℕ)
    (i : Fin (c + m)) : List RealBlock :=
  (pad (List.ofFn dss) j m)[i.val]'(by rw [length_pad, List.length_ofFn]; exact i.isLt)

private theorem ofFn_paddedClasses {c : ℕ} (dss : Fin c → List RealBlock) (j : Fin c) (m : ℕ) :
    List.ofFn (paddedClasses dss j m) = pad (List.ofFn dss) j m := by
  apply List.ext_getElem
  · simp only [List.length_ofFn, length_pad]
  · intro i hi hj
    rw [List.getElem_ofFn]
    rfl

private theorem paddedClasses_at {c : ℕ} (dss : Fin c → List RealBlock) (j : Fin c) (m : ℕ)
    (i : Fin c) : paddedClasses dss j m (shiftedIndex j m i) = dss i := by
  have hlen : ((List.ofFn dss).take j.val).length = j.val := by simp
  have hlen' : (((List.ofFn dss).take j.val) ++ List.replicate m []).length = j.val + m := by
    simp only [List.length_append, hlen, List.length_replicate]
  by_cases hij : i < j
  · have hi : i.val < j.val := hij
    simp only [paddedClasses, shiftedIndex, ite_eq_left hij, pad]
    rw [List.getElem_append_left (by omega : i.val < _),
      List.getElem_append_left (by omega : i.val < _), List.getElem_take, List.getElem_ofFn]
  · have hi : j.val ≤ i.val := Nat.le_of_not_gt hij
    simp only [paddedClasses, shiftedIndex, ite_eq_right hij, pad]
    rw [List.getElem_append_right (by omega : _ ≤ i.val + m), List.getElem_drop, List.getElem_ofFn]
    congr 1
    apply Fin.ext
    change j.val + (i.val + m - _) = i.val
    omega

private theorem paddedClasses_empty {c : ℕ} (dss : Fin c → List RealBlock) (j : Fin c) (m : ℕ)
    (k : Fin (c + m)) (hj : j.val ≤ k.val) (hk : k.val < j.val + m) :
    paddedClasses dss j m k = [] := by
  have hlen : ((List.ofFn dss).take j.val).length = j.val := by simp
  have hlen' : (((List.ofFn dss).take j.val) ++ List.replicate m []).length = j.val + m := by
    simp only [List.length_append, hlen, List.length_replicate]
  simp only [paddedClasses, pad]
  rw [List.getElem_append_left (by omega : k.val < _),
    List.getElem_append_right (by omega : _ ≤ k.val), List.getElem_replicate]

private theorem paddedClasses_mem_index {c : ℕ} (dss : Fin c → List RealBlock) (j : Fin c) (m : ℕ)
    {k : Fin (c + m)} {x : RealBlock} (hx : x ∈ paddedClasses dss j m k) :
    ∃ i : Fin c, k = shiftedIndex j m i := by
  by_cases hkj : k.val < j.val
  · let i : Fin c := ⟨k.val, hkj.trans j.isLt⟩
    exact ⟨i, Fin.ext (by simp [shiftedIndex, i, show i < j from hkj])⟩
  · have hkm : j.val + m ≤ k.val := by
      by_contra! h
      rw [paddedClasses_empty dss j m k (Nat.le_of_not_gt hkj) h] at hx
      exact List.not_mem_nil hx
    let i : Fin c := ⟨k.val - m, by have := k.isLt; omega⟩
    have hjk : ¬ i < j := by change ¬ k.val - m < j.val; omega
    refine ⟨i, Fin.ext ?_⟩
    simp only [shiftedIndex, ite_eq_right hjk]
    change k.val = (k.val - m) + m
    omega

private theorem start_eq_sum_take {c : ℕ} (s : Fin c → ℕ) (i : ℕ) (hi : i ≤ c) :
    start s i = ((List.ofFn s).take i).sum := by
  let f : ℕ → ℕ := fun r => if hr : r < c then s ⟨r, hr⟩ else 0
  rw [List.sum_take_ofFn]
  change (∑ p ∈ Finset.range i, f p) = ∑ p with p.val < i, s p
  rw [← Fin.sum_univ_eq_sum_range f i]
  refine Finset.sum_bij (fun p _ => Fin.castLE hi p) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castLE]
    exact p.isLt
  · intro a _ b _ h
    exact Fin.ext (congrArg (fun z : Fin c => z.val) h)
  · intro p hp
    have h : p.val < i := (Finset.mem_filter.mp hp).2
    exact ⟨⟨p.val, h⟩, Finset.mem_univ _, rfl⟩
  · intro a _
    simp only [f, dite_eq_left (a.isLt.trans_le hi)]
    rfl

private theorem start_padded_at {c : ℕ} (dss : Fin c → List RealBlock) (j : Fin c) (m : ℕ)
    (i : Fin c) :
    start (sz (paddedClasses dss j m)) (shiftedIndex j m i) = start (sz dss) i := by
  let L := List.ofFn dss
  have hlen : (L.take j.val).length = j.val := by simp [L]
  have hlen' : (L.take j.val ++ List.replicate m []).length = j.val + m := by
    simp only [List.length_append, hlen, List.length_replicate]
  have hof : ∀ {d : ℕ} (cs : Fin d → List RealBlock),
      List.ofFn (sz cs) = (List.ofFn cs).map realRank := fun cs => List.map_ofFn.symm
  rw [start_eq_sum_take _ _ (shiftedIndex j m i).isLt.le, start_eq_sum_take _ _ i.isLt.le,
    hof, hof, ofFn_paddedClasses, ← List.map_take, ← List.map_take]
  change (((pad L j.val m).take (shiftedIndex j m i).val).map realRank).sum =
    ((L.take i.val).map realRank).sum
  by_cases hij : i < j
  · have hi : i.val ≤ j.val := hij.le
    simp only [shiftedIndex, ite_eq_left hij, pad]
    rw [List.take_append_of_le_length (by omega : i.val ≤ _),
      List.take_append_of_le_length (by omega : i.val ≤ _), List.take_take, min_eq_left hi]
  · have hi : j.val ≤ i.val := Nat.le_of_not_gt hij
    simp only [shiftedIndex, ite_eq_right hij, pad]
    rw [List.take_append, List.take_of_length_le (by omega : _ ≤ i.val + m),
      hlen', show i.val + m - (j.val + m) = i.val - j.val by omega]
    have hpre : L.take j.val ++ (L.drop j.val).take (i.val - j.val) = L.take i.val := by
      conv_rhs => rw [← List.take_append_drop j.val L, List.take_append,
        List.take_of_length_le (by omega : _ ≤ i.val), hlen]
    rw [← hpre]
    simp only [List.map_append, List.sum_append, List.map_replicate, realRank_nil, List.sum_replicate,
      smul_zero, add_zero]

/-- Insert `m` empty classes before class `j`. The list and the real tie
conditions are preserved, and the class index increases by `m` at and after
its first position. -/
def RealTieClassGapStatement : Prop :=
  ∀ (c : ℕ) (dss : Fin c → List RealBlock) (j : Fin c) (m : ℕ),
    (∀ i, ∀ x ∈ dss i, ∀ y ∈ dss i, realBlockExponent x = realBlockExponent y) →
    (∀ i k : Fin c, i < k → ∀ x ∈ dss i, ∀ y ∈ dss k, realBlockExponent y < realBlockExponent x) →
    ∃ (ds' : Fin (c + m) → List RealBlock) (hn : (∑ k, sz ds' k) = ∑ k, sz dss k),
      flat ds' = flat dss ∧
      (∀ i, ∀ x ∈ ds' i, ∀ y ∈ ds' i, realBlockExponent x = realBlockExponent y) ∧
      (∀ i k : Fin (c + m), i < k → ∀ x ∈ ds' i, ∀ y ∈ ds' k, realBlockExponent y < realBlockExponent x) ∧
      ∀ p : Fin (∑ k, sz dss k),
        (cls (sz ds') (Fin.cast hn.symm p)).val =
          (cls (sz dss) p).val + if start (sz dss) j ≤ p.val then m else 0

theorem realTieClassGap : RealTieClassGapStatement := by
  intro c dss j m heq hlt
  let ds' := paddedClasses dss j m
  have hflat : flat ds' = flat dss := by
    rw [flat, flat, ofFn_paddedClasses, flatten_pad]
  have hn : (∑ k, sz ds' k) = ∑ k, sz dss k :=
    (realRank_flat ds').symm.trans ((congrArg realRank hflat).trans (realRank_flat dss))
  refine ⟨ds', hn, hflat, ?_, ?_, ?_⟩
  · intro i x hx y hy
    obtain ⟨k, rfl⟩ := paddedClasses_mem_index dss j m hx
    dsimp only [ds'] at hx hy
    rw [paddedClasses_at] at hx hy
    exact heq k x hx y hy
  · intro i k hik x hx y hy
    obtain ⟨i', rfl⟩ := paddedClasses_mem_index dss j m hx
    obtain ⟨k', rfl⟩ := paddedClasses_mem_index dss j m hy
    dsimp only [ds'] at hx hy
    rw [paddedClasses_at] at hx hy
    exact hlt _ _ ((shiftedIndex_strictMono j m).lt_iff_lt.mp hik) x hx y hy
  · intro p
    let i := cls (sz dss) p
    obtain ⟨a, ha⟩ := pos_cls (sz dss) p
    have hs : sz ds' (shiftedIndex j m i) = sz dss i :=
      congrArg realRank (paddedClasses_at dss j m i)
    have hp : pos (sz ds') (shiftedIndex j m i) (Fin.cast hs.symm a) = Fin.cast hn.symm p := by
      apply Fin.ext
      rw [val_pos, start_padded_at, Fin.val_cast, Fin.val_cast, ← ha, val_pos]
    rw [← hp, cls_pos, ← show i = cls (sz dss) p from rfl, shiftedIndex]
    by_cases hij : i < j
    · have hn' : ¬ start (sz dss) j ≤ p.val := fun h =>
        (not_le_of_gt hij) ((start_le_iff (sz dss) j p).mp h)
      simp [hij, hn']
    · have hy : start (sz dss) j ≤ p.val := (start_le_iff (sz dss) j p).mpr (not_lt.mp hij)
      simp [hij, hy]

end RealTieClassGap

end Langlands.Archimedean
