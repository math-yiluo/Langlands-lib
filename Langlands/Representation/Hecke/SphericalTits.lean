import Langlands.Representation.Hecke.SphericalAlcoveRules
import Langlands.Group.TitsSystemBruhat

/-! # Transporting a Tits system to an alcove gallery -/

noncomputable section

namespace Langlands.Hecke.SphericalTranslation

open Langlands.Group Langlands.Group.TitsSystem TestFunction HarishChandraSchwartz

variable {W Y H G : Type*} [Group W] [Group Y] [Group H] [Group G]
  {B M : Subgroup H} {π : M →* W} {S : Set W} (T : IsTitsSystem B M π S)
  (P : Gallery Y) (e : W ≃* Y) (he : ∀ s, s ∈ S ↔ P.Simple (e s))

include he in
private theorem le_word (l : List W) (hl : ∀ s ∈ l, s ∈ S) :
    P.len (e l.prod) ≤ l.length := by
  induction l with
  | nil => simp
  | cons s l ih =>
    have hs := (he s).mp (hl _ List.mem_cons_self)
    have h := ih (fun t ht => hl _ (List.mem_cons_of_mem _ ht))
    rw [List.prod_cons, map_mul, List.length_cons]
    exact (P.subadditive _ _).trans (by rw [P.simple_len hs, add_comm]; omega)

include T he in
private theorem word_le (w : W) : length S w ≤ P.len (e w) := by
  by_cases hw : e w = 1
  · have h1 : w = 1 := e.injective (hw.trans (map_one e).symm)
    rw [h1]
    exact (length_le (S := S) [] (by simp)).trans (Nat.zero_le _)
  obtain ⟨s, t, hs, hst, hl⟩ := P.factor _ hw
  have h : w = e.symm s * e.symm t := e.injective (by simp [hst])
  have hs' := (he (e.symm s)).mpr (by simpa using hs)
  have ht := word_le (e.symm t)
  rw [e.apply_symm_apply] at ht
  rw [hl, h]
  exact (length_mul_left_le T.mul_self T.closure_eq hs' _).trans (Nat.add_le_add_right ht 1)
termination_by P.len (e w)
decreasing_by rw [e.apply_symm_apply, hl]; omega

include T he in
theorem word_length (w : W) : length S w = P.len (e w) := by
  refine le_antisymm (word_le T P e he w) ?_
  obtain ⟨l, hl, hs, hw⟩ := exists_word_length T.mul_self T.closure_eq w
  simpa only [hl, hw] using le_word P e he l hs

include T in
private theorem panel_subgroup {s : W} (hs : s ∈ S) :
    ∃ L : Subgroup H, (L : Set H) = (B : Set H) ∪ cell B π s := by
  have hinv : s⁻¹ = s := inv_eq_of_mul_eq_one_right (T.mul_self _ hs)
  refine ⟨{ carrier := (B : Set H) ∪ cell B π s
            one_mem' := Or.inl B.one_mem
            mul_mem' := ?_
            inv_mem' := ?_ }, rfl⟩
  · rintro x y (hx | hx) (hy | hy)
    · exact Or.inl (B.mul_mem hx hy)
    · exact Or.inr (mul_mem_cell_left hy hx)
    · exact Or.inr (mul_mem_cell_right hx hy)
    · have h := T.mul_mem_cell_simple hs hx hy
      rw [T.mul_self _ hs, T.cell_one, Set.union_comm] at h
      exact h
  · rintro x (hx | hx)
    · exact Or.inl (B.inv_mem hx)
    · exact Or.inr (hinv ▸ inv_mem_cell hx : x⁻¹ ∈ cell B π s)

variable [TopologicalSpace G] (I : OpenSubgroup G) (f : H →* G) (hf : Function.Injective f)
  (hi : B.map f = I.toSubgroup)

include T hi in
private theorem image_cell {n : M} {w : W} (hn : π n = w) :
    f '' cell B π w = doubleCosetSet I (f n) := by
  ext g
  rw [mem_doubleCosetSet]
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := T.exists_eq_of_mem_cell hy hn
    exact ⟨f a, show f a ∈ I.toSubgroup from hi ▸ Subgroup.mem_map_of_mem f ha,
      f b, show f b ∈ I.toSubgroup from hi ▸ Subgroup.mem_map_of_mem f hb, by simp⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    change a ∈ I.toSubgroup at ha
    change b ∈ I.toSubgroup at hb
    rw [← hi] at ha hb
    obtain ⟨a, ha, rfl⟩ := ha
    obtain ⟨b, hb, rfl⟩ := hb
    exact ⟨a * n.val * b, ⟨n, hn, a, ha, b, hb, rfl⟩, by simp⟩

include T he in
private theorem up_cell {s w : W} (hs : s ∈ S)
    (hl : P.len (e (w * s)) = P.len (e w) + 1)
    {y z : H} (hy : y ∈ cell B π w) (hz : z ∈ cell B π s) : y * z ∈ cell B π (w * s) := by
  have hinv : s⁻¹ = s := inv_eq_of_mul_eq_one_right (T.mul_self _ hs)
  have hle : length S w⁻¹ ≤ length S (s * w⁻¹) := by
    rw [show s * w⁻¹ = (w * s)⁻¹ by rw [mul_inv_rev, hinv], word_length T P e he,
      word_length T P e he, map_inv, map_inv, P.len_inv, P.len_inv, hl]
    exact Nat.le_succ _
  have hz' := inv_mem_cell hz
  rw [hinv] at hz'
  have h := inv_mem_cell (T.mul_mem_cell_of_length_le hs hle hz' (inv_mem_cell hy))
  simpa only [mul_inv_rev, inv_inv, hinv] using h

include T he hi hf in
/-- Embed the Bruhat cells in the ambient group. Only simple indices must be supplied. -/
theorem exists_cosets (q : ℕ) (hq : 1 ≤ q)
    (hidx : ∀ n : M, P.Simple (e (π n)) → doubleCosetIndex I.toSubgroup (f n) = q) :
    ∃ D : Cosets P I, ∀ y, ∃ n : M, e (π n) = y ∧ D.rep y = f n := by
  choose n hn using fun y : Y => T.surjective (e.symm y)
  let r := fun y => f (n y)
  have heq (y : Y) : f '' cell B π (e.symm y) = doubleCosetSet I (r y) :=
    image_cell T I f hi (hn y)
  have hinj : Function.Injective (fun y => doubleCosetSet I (r y)) := by
    intro y z he'
    change doubleCosetSet I (r y) = doubleCosetSet I (r z) at he'
    have h : r y ∈ doubleCosetSet I (r z) := by rw [← he']; exact mem_doubleCosetSet_self I (r y)
    rw [← heq] at h
    obtain ⟨u, hu, hu'⟩ := h
    have : u = (n y).val := hf hu'
    subst u
    exact e.symm.injective (T.eq_of_mem_cell (mem_cell_of_eq (hn y)) hu)
  have h1 : r 1 ∈ I := by
    have h := hn 1
    rw [map_one] at h
    change f (n 1) ∈ I.toSubgroup
    rw [← hi]
    exact Subgroup.mem_map_of_mem _ ((T.mem_iff _).mpr h)
  refine ⟨⟨r, h1, hinj, ?_, q, hq, ?_, ?_⟩, fun y => ⟨n y, by rw [hn, e.apply_symm_apply], rfl⟩⟩
  · intro s hs
    have hs' := (he (e.symm s)).mpr (by simpa using hs)
    constructor
    · intro h
      change f (n s) ∈ I.toSubgroup at h
      rw [← hi] at h
      obtain ⟨a, ha, he'⟩ := h
      have := hf he'
      subst a
      exact T.ne_one _ hs' ((hn s).symm.trans ((T.mem_iff _).mp ha))
    · obtain ⟨L, hL⟩ := panel_subgroup T hs'
      refine ⟨L.map f, ?_⟩
      change f '' (L : Set H) = _
      rw [hL, Set.image_union, heq]
      exact congrArg (fun B' : Subgroup G => (B' : Set G) ∪ doubleCosetSet I (r s)) hi
  · intro s hs
    apply hidx
    rwa [hn, e.apply_symm_apply]
  · intro w s hs hl k hk
    change k ∈ I.toSubgroup at hk
    rw [← hi] at hk
    obtain ⟨a, ha, rfl⟩ := hk
    have hs' := (he (e.symm s)).mpr (by simpa using hs)
    rw [← heq, map_mul]
    refine ⟨(n w).val * a * (n s).val, up_cell T P e he hs' ?_
      (mul_mem_cell_right (mem_cell_of_eq (hn w)) ha) (mem_cell_of_eq (hn s)), ?_⟩
    · simpa using hl
    · simp [r]

end Langlands.Hecke.SphericalTranslation
