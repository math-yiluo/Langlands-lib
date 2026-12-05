import Langlands.Covering.KazhdanPatterson.KPLeviWeylIntersections
import Mathlib.Data.Fin.Tuple.Sort

/-! # Standard position of a coordinate function

A function `f : Fin r → X` is interval-valued if each of its values is taken on an interval of
coordinates. Every function becomes interval-valued after a permutation of the coordinates. For
an interval-valued `f`, the simple roots whose two coordinates have equal values form a set
`L` whose blocks are exactly the level sets of `f`. -/

namespace Langlands.KazhdanPatterson

variable {r : ℕ} {X : Type*}

/-- Each value of `f` is taken on an interval of coordinates. -/
def IsIntervalValued (f : Fin r → X) : Prop :=
  ∀ a k b : Fin r, a ≤ k → k ≤ b → f a = f b → f k = f a

open Classical in
/-- The simple roots whose two coordinates have the same value under `f`. -/
noncomputable def equalValueRoots (f : Fin r → X) : Finset (Fin (r - 1)) :=
  Finset.univ.filter fun t => f (rootLow t) = f (rootHigh t)

theorem mem_equalValueRoots (f : Fin r → X) (t : Fin (r - 1)) :
    t ∈ equalValueRoots f ↔ f (rootLow t) = f (rootHigh t) := by
  classical
  simp [equalValueRoots]

/-- Two ordered coordinates lie in one block of `equalValueRoots f` if and only if `f` is
constant between them. -/
theorem kpBlock_equalValueRoots_eq_iff_of_le (f : Fin r → X) {a b : Fin r} (hab : a ≤ b) :
    kpBlock (equalValueRoots f) a = kpBlock (equalValueRoots f) b ↔
      ∀ k, a ≤ k → k ≤ b → f k = f a := by
  rw [kpBlock_eq_iff_of_le _ hab]
  constructor
  · intro h
    have key : ∀ m : ℕ, ∀ hm : a.val + m ≤ b.val,
        f ⟨a.val + m, lt_of_le_of_lt hm b.isLt⟩ = f a := by
      intro m
      induction m with
      | zero => intro _; rfl
      | succ m ih =>
        intro hm
        have hc : a.val + m < r - 1 := by have := b.isLt; omega
        have hmem := (mem_equalValueRoots f ⟨a.val + m, hc⟩).mp
          (h ⟨a.val + m, hc⟩ (by change a.val ≤ a.val + m; omega)
            (by change a.val + m < b.val; omega))
        rw [← ih (by omega)]
        exact hmem.symm
    intro k hak hkb
    have hk := key (k.val - a.val) (by
      have h1 : a.val ≤ k.val := hak
      have h2 : k.val ≤ b.val := hkb
      omega)
    have hk' : (⟨a.val + (k.val - a.val), lt_of_le_of_lt (by
        have h1 : a.val ≤ k.val := hak
        have h2 : k.val ≤ b.val := hkb
        omega) b.isLt⟩ : Fin r) = k := Fin.ext (by
      have h1 : a.val ≤ k.val := hak
      change a.val + (k.val - a.val) = k.val
      omega)
    rw [hk'] at hk
    exact hk
  · intro h c hac hcb
    rw [mem_equalValueRoots]
    have hlow := h (rootLow c) (by change a.val ≤ c.val; exact hac)
      (by change c.val ≤ b.val; omega)
    have hhigh := h (rootHigh c) (by change a.val ≤ c.val + 1; omega)
      (by change c.val + 1 ≤ b.val; omega)
    rw [hlow, hhigh]

/-- For an interval-valued `f`, the blocks of `equalValueRoots f` are the level sets of `f`. -/
theorem kpBlock_equalValueRoots_eq_iff {f : Fin r → X} (hf : IsIntervalValued f) (a b : Fin r) :
    kpBlock (equalValueRoots f) a = kpBlock (equalValueRoots f) b ↔ f a = f b := by
  rcases le_total a b with hab | hba
  · rw [kpBlock_equalValueRoots_eq_iff_of_le f hab]
    constructor
    · intro h
      exact (h b hab le_rfl).symm
    · intro h k hak hkb
      exact hf a k b hak hkb h
  · rw [eq_comm, kpBlock_equalValueRoots_eq_iff_of_le f hba, eq_comm]
    constructor
    · intro h
      exact (h a hba le_rfl).symm
    · intro h k hbk hka
      exact hf b k a hbk hka h

/-- Every coordinate function becomes interval-valued after a permutation of the coordinates. -/
theorem exists_perm_isIntervalValued (f : Fin r → X) :
    ∃ w : Equiv.Perm (Fin r), IsIntervalValued (f ∘ w) := by
  classical
  let key : Fin r → Fin r := fun i =>
    (Finset.univ.filter fun j => f j = f i).min' ⟨i, by simp⟩
  have hkey_mem : ∀ i, f (key i) = f i := fun i => by
    have := Finset.min'_mem (Finset.univ.filter fun j => f j = f i) ⟨i, by simp⟩
    simpa using this
  have hkey : ∀ i j, key i = key j ↔ f i = f j := by
    intro i j
    constructor
    · intro h
      rw [← hkey_mem i, h, hkey_mem j]
    · intro h
      simp only [key, h]
  refine ⟨Tuple.sort key, fun a k b hak hkb hab => ?_⟩
  have hmono := Tuple.monotone_sort key
  have h1 : key (Tuple.sort key a) = key (Tuple.sort key b) := (hkey _ _).mpr hab
  have h2 : key (Tuple.sort key a) ≤ key (Tuple.sort key k) := hmono hak
  have h3 : key (Tuple.sort key k) ≤ key (Tuple.sort key b) := hmono hkb
  exact (hkey _ _).mp (le_antisymm (h3.trans h1.symm.le) h2)

end Langlands.KazhdanPatterson
