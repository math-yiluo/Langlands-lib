import Langlands.Covering.KazhdanPatterson.CoverStandardFamily
import Langlands.Representation.CuspidalSupport.BlockPermutation
import Langlands.Representation.Geometric.BlockWeylCutProof
import Langlands.Representation.Geometric.WeylUniquenessProof

/-! # Same-block relations of the standard Levis of `GL_r` indexed by simple roots

For a set `I` of simple roots of `GL_r`, two coordinates lie in the same block of the
standard Levi `M_I` exactly when no simple root outside `I` separates them. This module
records that relation (`RootSame`), the translation of Levi membership and Levi conjugation
of permutation lifts in a cover of `GL_r` into it, and the permutation combinatorics behind
the comparison of `i^K_I ρ` with `i^K_{I'} ρ'` for associated cuspidal data:

* the rank-one count: inside the Levi with simple roots `insert c I`, a permutation
  conjugating `M_I` onto a standard Levi is determined, modulo `W_I`, together with the
  target Levi, by the relative order of the images of the two coordinates `c` and `c + 1`;
* the adjacent swap: exchanging the blocks of `M_I` on both sides of a root `c ∉ I`;
* the descent measure and the case without descent, where the conjugating permutation
  lies in `W_I`.
-/

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape permutation)
open Geometric (blockIndex blockWeyl)

section Finset

/-- Two subsets of `S` of the same cardinality, both closed downwards inside `S` for a total
relation `R`, are equal. -/
theorem finset_eq_of_closed_of_card_eq {α : Type*} [DecidableEq α] (R : α → α → Prop)
    (hR : ∀ a b, R a b ∨ R b a) {S D D' : Finset α} (hD : D ⊆ S) (hD' : D' ⊆ S)
    (hcD : ∀ y ∈ D, ∀ t ∈ S, R t y → t ∈ D) (hcD' : ∀ y ∈ D', ∀ t ∈ S, R t y → t ∈ D')
    (hcard : D.card = D'.card) : D = D' := by
  have key : ∀ {D D' : Finset α}, D ⊆ S → D' ⊆ S → (∀ y ∈ D, ∀ t ∈ S, R t y → t ∈ D) →
      (∀ y ∈ D', ∀ t ∈ S, R t y → t ∈ D') → D.card ≤ D'.card → D ⊆ D' := by
    intro D D' hD hD' hcD hcD' hcard y hy
    by_contra hy'
    have hsub : D' ⊆ D.erase y := by
      intro t ht
      rcases hR y t with h | h
      · exact absurd (hcD' t ht y (hD hy) h) hy'
      · exact Finset.mem_erase.mpr ⟨fun e => hy' (e ▸ ht), hcD y hy t (hD' ht) h⟩
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hy] at h1
    have hpos : 0 < D.card := Finset.card_pos.mpr ⟨y, hy⟩
    omega
  exact Finset.Subset.antisymm (key hD hD' hcD hcD' hcard.le) (key hD' hD hcD' hcD hcard.ge)

end Finset

section RootSame

variable {r : ℕ}

/-- Two coordinates of `Fin r` lie in the same block of the standard Levi with simple roots
`I`: no simple root outside `I` separates them. -/
def RootSame (I : Finset (Fin (r - 1))) (a b : Fin r) : Prop :=
  ∀ i ∉ I, (a.val ≤ i.val ↔ b.val ≤ i.val)

/-- The left coordinate `k` of the simple root `k`. -/
def rootLow (k : Fin (r - 1)) : Fin r :=
  ⟨k.val, lt_of_lt_of_le k.isLt (Nat.sub_le r 1)⟩

/-- The right coordinate `k + 1` of the simple root `k`. -/
def rootHigh (k : Fin (r - 1)) : Fin r :=
  ⟨k.val + 1, by have := k.isLt; omega⟩

namespace RootSame

variable {I J : Finset (Fin (r - 1))}

theorem refl (a : Fin r) : RootSame I a a := fun _ _ => Iff.rfl

theorem symm {a b : Fin r} (h : RootSame I a b) : RootSame I b a :=
  fun i hi => (h i hi).symm

theorem trans {a b c : Fin r} (h : RootSame I a b) (h' : RootSame I b c) : RootSame I a c :=
  fun i hi => (h i hi).trans (h' i hi)

theorem mono (hIJ : I ⊆ J) {a b : Fin r} (h : RootSame I a b) : RootSame J a b :=
  fun i hi => h i fun h' => hi (hIJ h')

/-- Blocks are intervals. -/
theorem of_le_of_le {a b t : Fin r} (h : RootSame I a b) (hat : a ≤ t) (htb : t ≤ b) :
    RootSame I a t := by
  intro i hi
  have h1 := h i hi
  have hat' : a.val ≤ t.val := hat
  have htb' : t.val ≤ b.val := htb
  constructor
  · intro ha
    exact le_trans htb' (h1.mp ha)
  · intro ht
    exact le_trans hat' ht

end RootSame

theorem rootSame_rootLow_rootHigh_iff {I : Finset (Fin (r - 1))} (k : Fin (r - 1)) :
    RootSame I (rootLow k) (rootHigh k) ↔ k ∈ I := by
  constructor
  · intro h
    by_contra hk
    have h1 := h k hk
    simp only [rootLow, rootHigh] at h1
    omega
  · intro hk i hi
    have hik : i.val ≠ k.val := fun h => hi (Fin.ext h ▸ hk)
    simp only [rootLow, rootHigh]
    omega

/-- A set of simple roots is determined by its same-block relation. -/
theorem eq_of_rootSame_iff {I J : Finset (Fin (r - 1))}
    (h : ∀ a b, RootSame I a b ↔ RootSame J a b) : I = J := by
  ext k
  rw [← rootSame_rootLow_rootHigh_iff, h, rootSame_rootLow_rootHigh_iff]

/-- Coordinates in different blocks are separated by a simple root outside `I`. -/
theorem exists_root_between {I : Finset (Fin (r - 1))} {a b : Fin r} (hab : a < b)
    (h : ¬ RootSame I a b) : ∃ i ∉ I, a.val ≤ i.val ∧ i.val < b.val := by
  unfold RootSame at h
  push Not at h
  obtain ⟨i, hi, h⟩ := h
  have hab' : a.val < b.val := hab
  refine ⟨i, hi, ?_⟩
  omega

/-- The order of two different blocks is read on any of their coordinates. -/
theorem lt_of_not_rootSame {I : Finset (Fin (r - 1))} {a b a' b' : Fin r}
    (h : ¬ RootSame I a b) (ha : RootSame I a a') (hb : RootSame I b b') (hab : a < b) :
    a' < b' := by
  obtain ⟨i, hi, h1, h2⟩ := exists_root_between hab h
  have h3 : a'.val ≤ i.val := (ha i hi).mp h1
  have h4 : ¬ b'.val ≤ i.val := fun h' => by
    have := (hb i hi).mpr h'
    omega
  exact Fin.lt_def.mpr (by omega)

theorem blockIndex_kpRootShape_eq_iff (I : Finset (Fin (r - 1))) (a b : Fin r) :
    blockIndex (kpRootShape r I) a = blockIndex (kpRootShape r I) b ↔ RootSame I a b := by
  rw [Geometric.blockIndex_eq_iff_cut_sides, kpRootShape_cuts]
  simp only [Finset.mem_compl]
  rfl

theorem mem_blockWeyl_kpRootShape_iff (I : Finset (Fin (r - 1))) (w : Equiv.Perm (Fin r)) :
    w ∈ blockWeyl (kpRootShape r I) ↔ ∀ a, RootSame I (w a) a := by
  change (∀ a, blockIndex _ (w a) = blockIndex _ a) ↔ _
  simp only [blockIndex_kpRootShape_eq_iff]

/-- The blocks of `M_I` are those of `M_{insert c I}` cut once more at `c`. -/
theorem rootSame_iff_insert {I : Finset (Fin (r - 1))} {c : Fin (r - 1)} (hc : c ∉ I)
    (a b : Fin r) :
    RootSame I a b ↔ RootSame (insert c I) a b ∧ (a.val ≤ c.val ↔ b.val ≤ c.val) := by
  constructor
  · intro h
    exact ⟨h.mono (Finset.subset_insert c I), h c hc⟩
  · rintro ⟨h1, h2⟩ i hi
    by_cases hic : i = c
    · subst hic
      exact h2
    · exact h1 i (by simp [hic, hi])

/-- **Rank-one count.** Inside the Levi with simple roots `L = insert c I`, a permutation
conjugating the blocks of `M_I` onto those of a standard Levi `M_J` is determined, modulo
`W_I` and together with `J`, by whether it keeps the coordinates `c` and `c + 1` in order. -/
theorem rankOne_eq_of_lt_iff {I J J' : Finset (Fin (r - 1))} {c : Fin (r - 1)} (hc : c ∉ I)
    {v v' : Equiv.Perm (Fin r)}
    (hvL : ∀ a, RootSame (insert c I) (v a) a) (hv'L : ∀ a, RootSame (insert c I) (v' a) a)
    (hvJ : ∀ a b, RootSame J (v a) (v b) ↔ RootSame I a b)
    (hv'J : ∀ a b, RootSame J' (v' a) (v' b) ↔ RootSame I a b)
    (hβ : v (rootLow c) < v (rootHigh c) ↔ v' (rootLow c) < v' (rootHigh c)) :
    J = J' ∧ ∀ y, RootSame I (v.symm y) (v'.symm y) := by
  set L := insert c I with hL
  set c0 := rootLow c
  set c1 := rootHigh c
  have hL01 : RootSame L c0 c1 := (rootSame_rootLow_rootHigh_iff c).mpr (Finset.mem_insert_self c I)
  have hI01 : ¬ RootSame I c0 c1 := fun h => hc ((rootSame_rootLow_rootHigh_iff c).mp h)
  have hc0 : c0.val ≤ c.val := le_rfl
  have hc1 : ¬ c1.val ≤ c.val := by simp [c1, rootHigh]
  have hsymmL : ∀ (u : Equiv.Perm (Fin r)), (∀ a, RootSame L (u a) a) →
      ∀ y, RootSame L (u.symm y) y := fun u hu y => by
    have := hu (u.symm y)
    rw [Equiv.apply_symm_apply] at this
    exact this.symm
  have hJsymm : ∀ (u : Equiv.Perm (Fin r)) (K : Finset (Fin (r - 1))),
      (∀ a b, RootSame K (u a) (u b) ↔ RootSame I a b) →
      ∀ y z, RootSame K y z ↔ RootSame I (u.symm y) (u.symm z) := fun u K hu y z => by
    rw [← hu, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  -- Outside the block of `L` containing `c`, both permutations keep the side of `c`.
  have hout : ∀ x y : Fin r, RootSame L x y → ¬ RootSame L y c0 →
      (x.val ≤ c.val ↔ y.val ≤ c.val) := by
    intro x y hxy hy
    constructor
    · intro hx
      by_contra hy'
      apply hy
      exact (hxy.symm.trans (hxy.of_le_of_le (Fin.le_iff_val_le_val.mpr hx)
        (Fin.le_iff_val_le_val.mpr (by omega))))
    · intro hyc
      by_contra hx'
      exact hy (hxy.symm.of_le_of_le (Fin.le_iff_val_le_val.mpr hyc)
        (Fin.le_iff_val_le_val.mpr (by omega)))
  -- Inside that block: the order of `u c`, `u (c + 1)` decides the side.
  have hside : ∀ (u : Equiv.Perm (Fin r)) (K : Finset (Fin (r - 1))),
      (∀ a, RootSame L (u a) a) → (∀ a b, RootSame K (u a) (u b) ↔ RootSame I a b) →
      ∀ y t, RootSame L y c0 → RootSame L t c0 → (u.symm y).val ≤ c.val →
        ¬ (u.symm t).val ≤ c.val → (u c0 < u c1 ↔ y < t) := by
    intro u K huL huK y t hy ht hyc htc
    have hy' : RootSame I (u.symm y) c0 :=
      (rootSame_iff_insert hc _ _).mpr ⟨(hsymmL u huL y).trans hy, by simp [hyc, hc0]⟩
    have ht' : RootSame I (u.symm t) c1 :=
      (rootSame_iff_insert hc _ _).mpr ⟨((hsymmL u huL t).trans ht).trans hL01, by simp [htc, hc1]⟩
    have hyK : RootSame K y (u c0) := by
      rw [hJsymm u K huK, Equiv.symm_apply_apply]
      exact hy'
    have htK : RootSame K t (u c1) := by
      rw [hJsymm u K huK, Equiv.symm_apply_apply]
      exact ht'
    have hK01 : ¬ RootSame K (u c0) (u c1) := by
      rw [huK]
      exact hI01
    constructor
    · intro h
      exact lt_of_not_rootSame hK01 hyK.symm htK.symm h
    · intro h
      by_contra h'
      have hne : u c0 ≠ u c1 := fun e => hK01 (e ▸ RootSame.refl _)
      have h2 : u c1 < u c0 := lt_of_le_of_ne (not_lt.mp h') hne.symm
      exact absurd (lt_of_not_rootSame (fun e => hK01 e.symm) htK.symm hyK.symm h2)
        (not_lt.mpr h.le)
  -- The sides inside the block containing `c`.
  classical
  let S : Finset (Fin r) := Finset.univ.filter fun y => RootSame L y c0
  let P : Finset (Fin r) := S.filter fun x => x.val ≤ c.val
  let Dof : Equiv.Perm (Fin r) → Finset (Fin r) := fun u =>
    S.filter fun y => (u.symm y).val ≤ c.val
  have hDcard : ∀ u : Equiv.Perm (Fin r), (∀ a, RootSame L (u a) a) → (Dof u).card = P.card := by
    intro u hu
    have : Dof u = P.map u.toEmbedding := by
      ext y
      simp only [Dof, S, P, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map_equiv]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨(hsymmL u hu y).trans h1, h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨(hsymmL u hu y).symm.trans h1, h2⟩
    rw [this, Finset.card_map]
  have hDsub : ∀ u, Dof u ⊆ S := fun u => Finset.filter_subset _ _
  have hDclosed : ∀ (u : Equiv.Perm (Fin r)) (K : Finset (Fin (r - 1))),
      (∀ a, RootSame L (u a) a) → (∀ a b, RootSame K (u a) (u b) ↔ RootSame I a b) →
      (u c0 < u c1 → ∀ y ∈ Dof u, ∀ t ∈ S, t ≤ y → t ∈ Dof u) ∧
      (¬ u c0 < u c1 → ∀ y ∈ Dof u, ∀ t ∈ S, y ≤ t → t ∈ Dof u) := by
    intro u K huL huK
    constructor
    · intro hlt y hy t ht hty
      by_contra htD
      simp only [Dof, S, Finset.mem_filter, Finset.mem_univ, true_and] at hy ht htD
      have := (hside u K huL huK y t hy.1 ht hy.2 (fun h => htD ⟨ht, h⟩)).mp hlt
      exact absurd hty (not_le.mpr this)
    · intro hlt y hy t ht hyt
      by_contra htD
      simp only [Dof, S, Finset.mem_filter, Finset.mem_univ, true_and] at hy ht htD
      have h1 : ¬ y < t := fun h => hlt ((hside u K huL huK y t hy.1 ht hy.2 (fun h => htD ⟨ht, h⟩)).mpr h)
      have hyt' : y = t := le_antisymm hyt (not_lt.mp h1)
      subst hyt'
      exact htD ⟨ht, hy.2⟩
  have hDeq : Dof v = Dof v' := by
    by_cases hlt : v c0 < v c1
    · exact finset_eq_of_closed_of_card_eq (· ≤ ·) le_total (hDsub v) (hDsub v')
        ((hDclosed v J hvL hvJ).1 hlt) ((hDclosed v' J' hv'L hv'J).1 (hβ.mp hlt))
        ((hDcard v hvL).trans (hDcard v' hv'L).symm)
    · exact finset_eq_of_closed_of_card_eq (fun t y => y ≤ t) (fun a b => le_total b a)
        (hDsub v) (hDsub v') ((hDclosed v J hvL hvJ).2 hlt)
        ((hDclosed v' J' hv'L hv'J).2 (fun h => hlt (hβ.mpr h)))
        ((hDcard v hvL).trans (hDcard v' hv'L).symm)
  have hclaim : ∀ y, (v.symm y).val ≤ c.val ↔ (v'.symm y).val ≤ c.val := by
    intro y
    by_cases hy : RootSame L y c0
    · have h1 : y ∈ Dof v ↔ y ∈ Dof v' := by rw [hDeq]
      simpa [Dof, S, hy] using h1
    · exact (hout _ _ (hsymmL v hvL y) hy).trans (hout _ _ (hsymmL v' hv'L y) hy).symm
  have hLiff : ∀ (u : Equiv.Perm (Fin r)), (∀ a, RootSame L (u a) a) →
      ∀ y z, RootSame L (u.symm y) (u.symm z) ↔ RootSame L y z := fun u hu y z =>
    ⟨fun h => (hsymmL u hu y).symm.trans (h.trans (hsymmL u hu z)),
      fun h => (hsymmL u hu y).trans (h.trans (hsymmL u hu z).symm)⟩
  refine ⟨eq_of_rootSame_iff fun y z => ?_, fun y => ?_⟩
  · rw [hJsymm v J hvJ, hJsymm v' J' hv'J, rootSame_iff_insert hc, rootSame_iff_insert hc,
      hLiff v hvL, hLiff v' hv'L, hclaim y, hclaim z]
  · exact (rootSame_iff_insert hc _ _).mpr
      ⟨(hsymmL v hvL y).trans (hsymmL v' hv'L y).symm, hclaim y⟩

/-- Without descent at the simple roots outside `I`, a permutation carrying the blocks of
`M_I` onto those of a standard Levi `M_J` keeps the order of coordinates lying in different
blocks. -/
theorem lt_of_noDescent {I J : Finset (Fin (r - 1))} {w : Equiv.Perm (Fin r)}
    (hwJ : ∀ a b, RootSame J (w a) (w b) ↔ RootSame I a b)
    (hnd : ∀ c ∉ I, w (rootLow c) < w (rootHigh c)) :
    ∀ a b, a < b → ¬ RootSame I a b → w a < w b := by
  suffices h : ∀ d : ℕ, ∀ a b : Fin r, b.val - a.val ≤ d → a < b → ¬ RootSame I a b →
      w a < w b by
    intro a b
    exact h _ a b le_rfl
  intro d
  induction d with
  | zero =>
    intro a b hd hab
    exact absurd hab (by rw [Fin.lt_def]; omega)
  | succ d ih =>
    intro a b hd hab hn
    obtain ⟨i, hi, h1, h2⟩ := exists_root_between hab hn
    have hc01 : ¬ RootSame J (w (rootLow i)) (w (rootHigh i)) := by
      rw [hwJ]
      exact fun h => hi ((rootSame_rootLow_rootHigh_iff i).mp h)
    have hlt := hnd i hi
    have hl : (rootLow i).val = i.val := rfl
    have hh : (rootHigh i).val = i.val + 1 := rfl
    have ha1 : w a < w (rootHigh i) := by
      by_cases ha0 : RootSame I a (rootLow i)
      · exact lt_of_not_rootSame hc01 ((hwJ _ _).mpr ha0.symm) (RootSame.refl _) hlt
      · have hlt' : a < rootLow i := by
          rcases lt_or_eq_of_le (show a ≤ rootLow i from Fin.le_def.mpr (by omega)) with h | h
          · exact h
          · exact absurd (h ▸ RootSame.refl a) ha0
        exact (ih a (rootLow i) (by omega) hlt' ha0).trans hlt
    have hna1 : ¬ RootSame J (w a) (w (rootHigh i)) := by
      rw [hwJ]
      intro h
      have := (h i hi).mp h1
      omega
    by_cases hb1 : RootSame I (rootHigh i) b
    · exact lt_of_not_rootSame hna1 (RootSame.refl _) ((hwJ _ _).mpr hb1) ha1
    · have hlt' : rootHigh i < b := by
        rcases lt_or_eq_of_le (show rootHigh i ≤ b from Fin.le_def.mpr (by omega)) with h | h
        · exact h
        · exact absurd (h ▸ RootSame.refl _) hb1
      exact ha1.trans (ih _ _ (by omega) hlt' hb1)

/-- **No descent.** A permutation carrying the blocks of `M_I` onto those of a standard Levi
`M_J` and keeping the coordinates `c`, `c + 1` in order for every simple root `c ∉ I` lies in
the Weyl group of `M_I`, and then `J = I`. -/
theorem rootSame_of_noDescent {I J : Finset (Fin (r - 1))} {w : Equiv.Perm (Fin r)}
    (hwJ : ∀ a b, RootSame J (w a) (w b) ↔ RootSame I a b)
    (hnd : ∀ c ∉ I, w (rootLow c) < w (rootHigh c)) :
    J = I ∧ ∀ a, RootSame I (w a) a := by
  classical
  have hmono := lt_of_noDescent hwJ hnd
  -- The coordinates of the earlier blocks, and those of the earlier blocks and the block of `x`.
  let Bel : Finset (Fin (r - 1)) → Fin r → Finset (Fin r) := fun K x =>
    Finset.univ.filter fun y => y < x ∧ ¬ RootSame K y x
  let Atm : Finset (Fin (r - 1)) → Fin r → Finset (Fin r) := fun K x =>
    Finset.univ.filter fun y => y < x ∨ RootSame K y x
  have hBel : ∀ K x, ∀ y ∈ Bel K x, ∀ t ∈ (Finset.univ : Finset (Fin r)), t ≤ y →
      t ∈ Bel K x := by
    intro K x y hy t _ hty
    simp only [Bel, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    refine ⟨lt_of_le_of_lt hty hy.1, fun h => hy.2 ?_⟩
    exact (h.of_le_of_le hty hy.1.le).symm.trans h
  have hAtm : ∀ K x, ∀ y ∈ Atm K x, ∀ t ∈ (Finset.univ : Finset (Fin r)), t ≤ y →
      t ∈ Atm K x := by
    intro K x y hy t _ hty
    simp only [Atm, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    by_cases htx : t < x
    · exact Or.inl htx
    · right
      rcases hy with hy | hy
      · exact absurd (lt_of_le_of_lt hty hy) htx
      · exact (hy.symm.of_le_of_le (not_lt.mp htx) hty).symm
  have hsame : ∀ K x z, RootSame K x z ↔ z ∈ Atm K x ∧ z ∉ Bel K x := by
    intro K x z
    simp only [Atm, Bel, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      exact ⟨Or.inr h.symm, fun h' => h'.2 h.symm⟩
    · rintro ⟨h1 | h1, h2⟩
      · by_contra h
        exact h2 ⟨h1, fun h' => h h'.symm⟩
      · exact h1.symm
  have horder : ∀ y x, ¬ RootSame I y x → (y < x ↔ w y < w x) := by
    intro y x hyx
    constructor
    · exact fun h => hmono y x h hyx
    · intro h
      by_contra h'
      have hne : x ≠ y := fun e => hyx (e ▸ RootSame.refl _)
      have := hmono x y (lt_of_le_of_ne (not_lt.mp h') hne) (fun e => hyx e.symm)
      exact absurd h (not_lt.mpr this.le)
  have hBelmap : ∀ x, (Bel I x).map w.toEmbedding = Bel J (w x) := by
    intro x
    ext y
    rw [Finset.mem_map_equiv]
    simp only [Bel, Finset.mem_filter, Finset.mem_univ, true_and]
    have e1 : RootSame J y (w x) ↔ RootSame I (w.symm y) x := by
      rw [← hwJ, Equiv.apply_symm_apply]
    rw [e1]
    by_cases hs : RootSame I (w.symm y) x
    · simp [hs]
    · simp only [hs, not_false_eq_true, and_true]
      rw [horder _ _ hs, Equiv.apply_symm_apply]
  have hAtmmap : ∀ x, (Atm I x).map w.toEmbedding = Atm J (w x) := by
    intro x
    ext y
    rw [Finset.mem_map_equiv]
    simp only [Atm, Finset.mem_filter, Finset.mem_univ, true_and]
    have e1 : RootSame J y (w x) ↔ RootSame I (w.symm y) x := by
      rw [← hwJ, Equiv.apply_symm_apply]
    rw [e1]
    by_cases hs : RootSame I (w.symm y) x
    · simp [hs]
    · simp only [hs, or_false]
      rw [horder _ _ hs, Equiv.apply_symm_apply]
  have hBeleq : ∀ x, Bel I x = Bel J (w x) := fun x =>
    finset_eq_of_closed_of_card_eq (· ≤ ·) le_total (Finset.subset_univ _)
      (Finset.subset_univ _) (hBel I x) (hBel J (w x))
      (by rw [← hBelmap x, Finset.card_map])
  have hAtmeq : ∀ x, Atm I x = Atm J (w x) := fun x =>
    finset_eq_of_closed_of_card_eq (· ≤ ·) le_total (Finset.subset_univ _)
      (Finset.subset_univ _) (hAtm I x) (hAtm J (w x))
      (by rw [← hAtmmap x, Finset.card_map])
  have key : ∀ x z, RootSame I x z ↔ RootSame J (w x) z := by
    intro x z
    rw [hsame, hsame, hBeleq, hAtmeq]
  have hfix : ∀ x, RootSame I x (w x) := fun x => (key x (w x)).mpr (RootSame.refl _)
  refine ⟨eq_of_rootSame_iff fun p z => ?_, fun a => (hfix a).symm⟩
  have h1 := key (w.symm p) z
  rw [Equiv.apply_symm_apply] at h1
  rw [← h1]
  have h2 := hfix (w.symm p)
  rw [Equiv.apply_symm_apply] at h2
  exact ⟨fun h => h2.symm.trans h, fun h => h2.trans h⟩

/-- **Adjacent swap.** For a simple root `c ∉ I`, the permutation exchanging the block of
`M_I` ending at `c` with the next block, keeping the positions inside each block and all other
blocks in place: it lies in the Weyl group of `M_{insert c I}`, carries the blocks of `M_I` onto
those of a standard Levi `M_{I''}`, reverses the order of `c` and `c + 1`, and reverses the
order of two coordinates in different blocks of `M_I` only when they lie in the two exchanged
blocks. -/
theorem exists_adjacentSwap (I : Finset (Fin (r - 1))) {c : Fin (r - 1)} (hc : c ∉ I) :
    ∃ (I'' : Finset (Fin (r - 1))) (s : Equiv.Perm (Fin r)),
      (∀ a, RootSame (insert c I) (s a) a) ∧
      (∀ a b, RootSame I'' (s a) (s b) ↔ RootSame I a b) ∧
      s (rootHigh c) < s (rootLow c) ∧
      ∀ a b, a < b → ¬ RootSame I a b → s b < s a →
        RootSame I a (rootLow c) ∧ RootSame I b (rootHigh c) := by
  classical
  set B := kpRootShape r I with hB
  have hbi : ∀ x y, blockIndex B x = blockIndex B y ↔ RootSame I x y :=
    blockIndex_kpRootShape_eq_iff I
  set j := blockIndex B (rootLow c) with hj
  set j' := blockIndex B (rootHigh c) with hj'
  have hl : (rootLow c).val = c.val := rfl
  have hh : (rootHigh c).val = c.val + 1 := rfl
  have hI01 : ¬ RootSame I (rootLow c) (rootHigh c) :=
    fun h => hc ((rootSame_rootLow_rootHigh_iff c).mp h)
  have hjj' : j < j' := by
    refine lt_of_le_of_ne (Geometric.blockIndex_monotone B
      (Fin.le_def.mpr (by omega))) ?_
    intro e
    exact hI01 ((hbi _ _).mp e)
  have hadj : ∀ m, j < m → j' ≤ m := by
    intro m hm
    have hz := Geometric.blockIndex_index B m ⟨0, B.positive m⟩
    set z := B.index m ⟨0, B.positive m⟩
    have hz0 : rootLow c < z := by
      by_contra h
      have := Geometric.blockIndex_monotone B (not_lt.mp h)
      rw [hz] at this
      exact absurd hm (not_lt.mpr this)
    have hz1 : rootHigh c ≤ z := Fin.le_def.mpr (by rw [Fin.lt_def] at hz0; omega)
    have := Geometric.blockIndex_monotone B hz1
    rwa [hz] at this
  obtain ⟨τ, hτ⟩ : ∃ τ : Equiv.Perm (Fin B.length), τ = Equiv.swap j j' := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : Equiv.Perm (Fin r), s = B.blockPermutation τ := ⟨_, rfl⟩
  obtain ⟨I'', hI''⟩ : ∃ I'' : Finset (Fin (r - 1)),
      I'' = BlockShape.leviRootSubsetEquiv r (B.permute τ) := ⟨_, rfl⟩
  have hbi'' : ∀ x y, blockIndex (B.permute τ) x = blockIndex (B.permute τ) y ↔
      RootSame I'' x y := by
    intro x y
    rw [← blockIndex_kpRootShape_eq_iff, hI'', kpRootShape_leviRootSubsetEquiv]
  have hτs : τ.symm = τ := by rw [hτ, Equiv.symm_swap]
  have hsb : ∀ a, (blockIndex (B.permute τ) (s a) : ℕ) = (τ (blockIndex B a) : ℕ) := by
    intro a
    rw [hs, CuspidalSupport.blockIndex_blockPermutation, hτs]
  have hτj : τ j = j' := by rw [hτ]; exact Equiv.swap_apply_left j j'
  have hτj' : τ j' = j := by rw [hτ]; exact Equiv.swap_apply_right j j'
  have hτo : ∀ m, m ≠ j → m ≠ j' → τ m = m := fun m h1 h2 => by
    rw [hτ]; exact Equiv.swap_apply_of_ne_of_ne h1 h2
  -- The swap reverses the order of two block labels only for `j < j'`.
  have hτrev : ∀ m m' : Fin B.length, m < m' → τ m' < τ m → m = j ∧ m' = j' := by
    intro m m' hmm' hrev
    by_cases hm : m = j
    · refine ⟨hm, ?_⟩
      by_contra hm'
      have hm'j : m' ≠ j := fun e => by rw [hm, e] at hmm'; exact lt_irrefl _ hmm'
      rw [hm, hτj, hτo m' hm'j hm'] at hrev
      exact absurd (hadj m' (hm ▸ hmm')) (not_le.mpr hrev)
    · exfalso
      by_cases hm2 : m = j'
      · rw [hm2] at hmm' hrev
        rw [hτj'] at hrev
        have hm'j : m' ≠ j := fun e => by rw [e] at hmm'; exact lt_asymm hmm' hjj'
        rw [hτo m' hm'j (ne_of_gt hmm')] at hrev
        exact lt_asymm hrev (hjj'.trans hmm')
      · rw [hτo m hm hm2] at hrev
        by_cases hm'1 : m' = j
        · rw [hm'1, hτj] at hrev
          rw [hm'1] at hmm'
          exact lt_asymm hrev (hmm'.trans hjj')
        · by_cases hm'2 : m' = j'
          · rw [hm'2, hτj'] at hrev
            exact absurd (hadj m hrev) (not_le.mpr (hm'2 ▸ hmm'))
          · rw [hτo m' hm'1 hm'2] at hrev
            exact lt_asymm hrev hmm'
  have hsRS : ∀ a b, RootSame I'' (s a) (s b) ↔ RootSame I a b := by
    intro a b
    rw [← hbi'', ← hbi, ← Fin.val_inj, hsb, hsb, Fin.val_inj, τ.injective.eq_iff]
  refine ⟨I'', s, ?_, hsRS, ?_, ?_⟩
  · -- `s` lies in the Weyl group of `M_{insert c I}`.
    intro a i hi
    have hic : i ≠ c := fun e => hi (e ▸ Finset.mem_insert_self c I)
    have hiI : i ∉ I := fun h => hi (Finset.mem_insert_of_mem h)
    set k := blockIndex B (rootLow i) with hk
    have hcut : ∀ x : Fin r, x.val ≤ i.val ↔ blockIndex B x ≤ k := by
      intro x
      constructor
      · intro hx
        exact Geometric.blockIndex_monotone B (Fin.le_def.mpr hx)
      · intro hx
        by_contra hx'
        have h1 : rootHigh i ≤ x := Fin.le_def.mpr (by simp only [rootHigh]; omega)
        have h2 := Geometric.blockIndex_monotone B h1
        have h3 : rootLow i ≤ rootHigh i := Fin.le_def.mpr (by simp only [rootLow, rootHigh]; omega)
        have h4 := Geometric.blockIndex_monotone B h3
        have : blockIndex B (rootLow i) = blockIndex B (rootHigh i) :=
          le_antisymm h4 (h2.trans hx)
        exact hiI ((rootSame_rootLow_rootHigh_iff i).mp ((hbi _ _).mp this))
    have hk' : ¬ (j ≤ k ∧ k < j') := by
      rintro ⟨h1, h2⟩
      have e1 := (hcut (rootLow c)).mpr h1
      have e2 : ¬ (rootHigh c).val ≤ i.val := fun e => absurd ((hcut _).mp e) (not_le.mpr h2)
      exact hic (Fin.ext (by omega))
    have hτk : ∀ m, τ m ≤ k ↔ m ≤ k := by
      intro m
      by_cases hm : m = j
      · rw [hm, hτj]
        constructor
        · exact fun h => hjj'.le.trans h
        · intro h
          by_contra h'
          exact hk' ⟨h, not_le.mp h'⟩
      · by_cases hm2 : m = j'
        · rw [hm2, hτj']
          constructor
          · intro h
            by_contra h'
            exact hk' ⟨h, not_le.mp h'⟩
          · exact fun h => hjj'.le.trans h
        · rw [hτo m hm hm2]
    let Dk : Finset (Fin r) := Finset.univ.filter fun x => blockIndex B x ≤ k
    let Dk'' : Finset (Fin r) := Finset.univ.filter fun x =>
      (blockIndex (B.permute τ) x : ℕ) ≤ k
    have hmap : Dk.map s.toEmbedding = Dk'' := by
      ext y
      rw [Finset.mem_map_equiv]
      simp only [Dk, Dk'', Finset.mem_filter, Finset.mem_univ, true_and]
      have := hsb (s.symm y)
      rw [Equiv.apply_symm_apply] at this
      rw [this, ← Fin.le_def, hτk]
    have hDeq : Dk = Dk'' := by
      refine finset_eq_of_closed_of_card_eq (· ≤ ·) le_total (Finset.subset_univ _)
        (Finset.subset_univ _) ?_ ?_ (by rw [← hmap, Finset.card_map])
      · intro y hy t _ hty
        simp only [Dk, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        exact (Geometric.blockIndex_monotone B hty).trans hy
      · intro y hy t _ hty
        simp only [Dk'', Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        exact le_trans (Fin.le_def.mp (Geometric.blockIndex_monotone (B.permute τ) hty)) hy
    have hsa : s a ∈ Dk ↔ s a ∈ Dk'' := by rw [hDeq]
    simp only [Dk, Dk'', Finset.mem_filter, Finset.mem_univ, true_and] at hsa
    rw [hcut, hcut, hsa, hsb, ← Fin.le_def, hτk]
  · have e1 := hsb (rootHigh c)
    have e2 := hsb (rootLow c)
    rw [← hj', hτj'] at e1
    rw [← hj, hτj] at e2
    by_contra h
    have := Fin.le_def.mp (Geometric.blockIndex_monotone (B.permute τ) (not_lt.mp h))
    rw [e1, e2] at this
    exact absurd hjj' (not_lt.mpr (Fin.le_def.mpr this))
  · intro a b hab hn hrev
    have hlt : blockIndex B a < blockIndex B b :=
      lt_of_le_of_ne (Geometric.blockIndex_monotone B hab.le) fun e => hn ((hbi _ _).mp e)
    have hlt'' : τ (blockIndex B b) < τ (blockIndex B a) := by
      have h1 := Geometric.blockIndex_monotone (B.permute τ) hrev.le
      have h2 : blockIndex (B.permute τ) (s b) ≠ blockIndex (B.permute τ) (s a) := fun e =>
        hn ((hsRS a b).mp ((hbi'' _ _).mp e.symm))
      rw [Fin.lt_def, ← hsb, ← hsb]
      exact Fin.lt_def.mp (lt_of_le_of_ne h1 h2)
    obtain ⟨ha, hb⟩ := hτrev _ _ hlt hlt''
    exact ⟨(hbi _ _).mp ha, (hbi _ _).mp hb⟩

open Classical in
/-- The pairs of coordinates `a < b` in different blocks of `M_I` whose order the permutation
`w` reverses. -/
noncomputable def descentPairs (I : Finset (Fin (r - 1))) (w : Equiv.Perm (Fin r)) :
    Finset (Fin r × Fin r) :=
  Finset.univ.filter fun p : Fin r × Fin r =>
    p.1 < p.2 ∧ ¬ RootSame I p.1 p.2 ∧ w p.2 < w p.1

theorem mem_descentPairs (I : Finset (Fin (r - 1))) (w : Equiv.Perm (Fin r))
    (p : Fin r × Fin r) :
    p ∈ descentPairs I w ↔ p.1 < p.2 ∧ ¬ RootSame I p.1 p.2 ∧ w p.2 < w p.1 := by
  classical
  unfold descentPairs
  rw [Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]

/-- Precomposing with an adjacent swap at a descent `c` lowers the number of reversed pairs. -/
theorem card_descentPairs_mul_inv_lt {I I'' J : Finset (Fin (r - 1))} {c : Fin (r - 1)}
    {s w : Equiv.Perm (Fin r)} (hc : c ∉ I)
    (hs : ∀ a b, RootSame I'' (s a) (s b) ↔ RootSame I a b)
    (hsc : s (rootHigh c) < s (rootLow c))
    (hord : ∀ a b, a < b → ¬ RootSame I a b → s b < s a →
      RootSame I a (rootLow c) ∧ RootSame I b (rootHigh c))
    (hwJ : ∀ a b, RootSame J (w a) (w b) ↔ RootSame I a b)
    (hdesc : w (rootHigh c) < w (rootLow c)) :
    (descentPairs I'' (w * s⁻¹)).card < (descentPairs I w).card := by
  classical
  have hI01 : ¬ RootSame I (rootLow c) (rootHigh c) :=
    fun h => hc ((rootSame_rootLow_rootHigh_iff c).mp h)
  have hc01 : (rootLow c, rootHigh c) ∈ descentPairs I w := by
    rw [mem_descentPairs]
    exact ⟨Fin.lt_def.mpr (by simp [rootLow, rootHigh]), hI01, hdesc⟩
  let f : Fin r × Fin r ↪ Fin r × Fin r :=
    ⟨fun p => (s.symm p.1, s.symm p.2), fun p q h => by
      simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at h
      exact Prod.ext h.1 h.2⟩
  have hsub : (descentPairs I'' (w * s⁻¹)).map f ⊆
      (descentPairs I w).erase (rootLow c, rootHigh c) := by
    intro q hq
    rw [Finset.mem_map] at hq
    obtain ⟨⟨a'', b''⟩, hp, rfl⟩ := hq
    rw [mem_descentPairs] at hp
    simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def] at hp
    obtain ⟨hlt, hn, hw⟩ := hp
    have ha : s (s.symm a'') = a'' := Equiv.apply_symm_apply s a''
    have hb : s (s.symm b'') = b'' := Equiv.apply_symm_apply s b''
    have hn' : ¬ RootSame I (s.symm a'') (s.symm b'') := by rw [← hs, ha, hb]; exact hn
    have hab : s.symm a'' < s.symm b'' := by
      by_contra h
      have hne : s.symm b'' ≠ s.symm a'' := fun e => hn' (e ▸ RootSame.refl _)
      have hba : s.symm b'' < s.symm a'' := lt_of_le_of_ne (not_lt.mp h) hne
      obtain ⟨h1, h2⟩ := hord _ _ hba (fun e => hn' e.symm) (by rw [ha, hb]; exact hlt)
      have hJ : ¬ RootSame J (w (s.symm b'')) (w (s.symm a'')) := by
        rw [hwJ]; exact fun e => hn' e.symm
      have := lt_of_not_rootSame hJ ((hwJ _ _).mpr h1) ((hwJ _ _).mpr h2) hw
      exact lt_asymm this hdesc
    refine Finset.mem_erase.mpr ⟨?_, ?_⟩
    · intro e
      have e' : (s.symm a'', s.symm b'') = (rootLow c, rootHigh c) := e
      rw [Prod.mk.injEq] at e'
      have e1 : a'' = s (rootLow c) := by rw [← ha, e'.1]
      have e2 : b'' = s (rootHigh c) := by rw [← hb, e'.2]
      rw [e1, e2] at hlt
      exact lt_asymm hlt hsc
    · rw [mem_descentPairs]
      exact ⟨hab, hn', hw⟩
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_map, Finset.card_erase_of_mem hc01] at h1
  have h2 : 0 < (descentPairs I w).card := Finset.card_pos.mpr ⟨_, hc01⟩
  omega

/-- An adjacent descent exists unless the blocks keep their order. -/
theorem exists_descent_or_noDescent (I : Finset (Fin (r - 1))) (w : Equiv.Perm (Fin r)) :
    (∃ c ∉ I, w (rootHigh c) < w (rootLow c)) ∨ ∀ c ∉ I, w (rootLow c) < w (rootHigh c) := by
  by_cases h : ∃ c ∉ I, w (rootHigh c) < w (rootLow c)
  · exact Or.inl h
  · right
    intro c hc
    push Not at h
    have hne : rootLow c ≠ rootHigh c := fun e => by
      have := congrArg Fin.val e
      simp [rootLow, rootHigh] at this
    exact lt_of_le_of_ne (h c hc) (w.injective.ne hne)

/-- A permutation in the Weyl group of `M_L` carrying the blocks of `M_I`, `I ⊆ L`, onto those
of a standard Levi `M_J` has `J ⊆ L`. -/
theorem subset_of_rootSame {I J L : Finset (Fin (r - 1))} {s : Equiv.Perm (Fin r)}
    (hIL : I ⊆ L) (hsL : ∀ a, RootSame L (s a) a)
    (hs : ∀ a b, RootSame J (s a) (s b) ↔ RootSame I a b) : J ⊆ L := by
  intro k hk
  rw [← rootSame_rootLow_rootHigh_iff (I := L)]
  have h := (rootSame_rootLow_rootHigh_iff (I := J) k).mpr hk
  have h' : RootSame I (s.symm (rootLow k)) (s.symm (rootHigh k)) := by
    rw [← hs, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact h
  have e1 := hsL (s.symm (rootLow k))
  rw [Equiv.apply_symm_apply] at e1
  have e2 := hsL (s.symm (rootHigh k))
  rw [Equiv.apply_symm_apply] at e2
  exact e1.trans ((h'.mono hIL).trans e2.symm)

/-- A descent at `c` of a permutation in the Weyl group of `M_K` forces `c ∈ K`. -/
theorem mem_of_descent {K : Finset (Fin (r - 1))} {w : Equiv.Perm (Fin r)} {c : Fin (r - 1)}
    (hwK : ∀ a, RootSame K (w a) a) (hdesc : w (rootHigh c) < w (rootLow c)) : c ∈ K := by
  by_contra hcK
  have h0 := (hwK (rootLow c) c hcK).mpr (le_refl c.val)
  have h1 : ¬ (w (rootHigh c)).val ≤ c.val := fun h => by
    have := (hwK (rootHigh c) c hcK).mp h
    simp [rootHigh] at this
  rw [Fin.lt_def] at hdesc
  omega

end RootSame

section Cover

open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

variable {F : Type*} [Field F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))

/-- A lift of a permutation matrix lies in `M̃_X` exactly when the permutation preserves the
blocks of `M_X`. -/
theorem mem_kpStandardLevi_iff_rootSame (X : Finset (Fin (r - 1))) {g : σ.Extension}
    {w : Equiv.Perm (Fin r)} (hw : projection σ g = permutation r F w) :
    g ∈ kpStandardLevi σ X ↔ ∀ a, RootSame X (w a) a := by
  rw [mem_kpStandardLevi, hw, CuspidalSupport.permutation_mem_levi_iff,
    mem_blockWeyl_kpRootShape_iff]

/-- A lift of a permutation matrix conjugating `M̃_I` onto `M̃_J` has a permutation
conjugating the standard Levi `M_I` onto `M_J`. -/
theorem conjugatesLevi_of_conj_mem_iff {I J : Finset (Fin (r - 1))} {g : σ.Extension}
    {w : Equiv.Perm (Fin r)} (hw : projection σ g = permutation r F w)
    (hg : ∀ x : σ.Extension, x ∈ kpStandardLevi σ J ↔ g⁻¹ * x * g ∈ kpStandardLevi σ I) :
    CuspidalSupport.ConjugatesLevi (F := F) (kpRootShape r I) (kpRootShape r J) w := by
  apply Subgroup.ext
  intro y
  obtain ⟨x, rfl⟩ := NormalizedTwoCocycle.Extension.projection_surjective σ y
  rw [Subgroup.mem_map_equiv, MulAut.conj_symm_apply, ← hw]
  have := hg x
  rw [mem_kpStandardLevi, mem_kpStandardLevi, map_mul, map_mul, map_inv] at this
  exact this.symm

/-- A lift of a permutation matrix conjugating `M̃_I` onto `M̃_J` carries the blocks of `M_I`
onto those of `M_J`. -/
theorem rootSame_iff_of_conj_mem_iff {I J : Finset (Fin (r - 1))} {g : σ.Extension}
    {w : Equiv.Perm (Fin r)} (hw : projection σ g = permutation r F w)
    (hg : ∀ x : σ.Extension, x ∈ kpStandardLevi σ J ↔ g⁻¹ * x * g ∈ kpStandardLevi σ I) :
    ∀ a b, RootSame J (w a) (w b) ↔ RootSame I a b := by
  have hc := conjugatesLevi_of_conj_mem_iff σ hw hg
  intro a b
  rw [← blockIndex_kpRootShape_eq_iff, ← blockIndex_kpRootShape_eq_iff]
  exact ⟨CuspidalSupport.blockIndex_eq_of_conjugatesLevi_apply hc,
    CuspidalSupport.blockIndex_eq_of_conjugatesLevi hc⟩

/-- Conversely, a lift of a permutation carrying the blocks of `M_I` onto those of `M_J`
conjugates `M̃_I` onto `M̃_J`. -/
theorem conj_mem_iff_of_rootSame {I J : Finset (Fin (r - 1))} {g : σ.Extension}
    {w : Equiv.Perm (Fin r)} (hw : projection σ g = permutation r F w)
    (hwJ : ∀ a b, RootSame J (w a) (w b) ↔ RootSame I a b) :
    ∀ x : σ.Extension, x ∈ kpStandardLevi σ J ↔ g⁻¹ * x * g ∈ kpStandardLevi σ I := by
  intro x
  rw [mem_kpStandardLevi, mem_kpStandardLevi, map_mul, map_mul, map_inv, hw,
    CuspidalSupport.levi_mem_iff, CuspidalSupport.levi_mem_iff]
  have hentry : ∀ a b, ((permutation r F w)⁻¹ * projection σ x * permutation r F w) a b =
      projection σ x (w a) (w b) := by
    intro a b
    rw [GeneralLinear.mul_permutation_entry, GeneralLinear.permutation_inv,
      GeneralLinear.permutation_mul_entry, inv_inv]
  simp only [hentry, Ne, blockIndex_kpRootShape_eq_iff]
  constructor
  · intro H a b hab
    exact H _ _ (by rwa [hwJ])
  · intro H c d hcd
    have := H (w.symm c) (w.symm d)
      (by rwa [← hwJ, Equiv.apply_symm_apply, Equiv.apply_symm_apply])
    rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at this

end Cover

end Langlands.KazhdanPatterson
