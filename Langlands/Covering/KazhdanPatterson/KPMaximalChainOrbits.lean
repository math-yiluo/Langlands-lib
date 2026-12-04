import Langlands.Covering.KazhdanPatterson.KPLeviDoubleCosets

/-! # The chain of Borel–maximal-parabolic double cosets in a covered Levi

Let `L` be a set of simple roots and `t₀ ∈ L` the last root of its `L`-block, so that the root
after `t₀` is not in `L`. Put `J = L \ {t₀}` and `k = rootHigh t₀`. The `J`-block of `k` is a
singleton, and the `J`-blocks are the `L`-blocks with `k` split off. A permutation `w` in
`KPLeviMinimalReps ∅ J L` (minimal in `W_J \ W_L / W_∅`: `w⁻¹` is increasing on the `J`-blocks)
is determined by the preimage `w⁻¹ k`. Ordering the `(B̃, P̃_J)`-orbits of the covered Levi `M̃_L`
by this position gives an ordered orbit cover whose initial unions are cut out by the first
nonzero entry in row `k` of the inverse matrix (`exists_kpLevi_chainOrderedDoubleCosets`), and
consecutive orbits are joined by a `(B̃, P̃_{t₀})`-orbit (`exists_kpLevi_adjacentOrbit`). -/

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape permutation)
open Geometric (blockIndex IsMinimalRepresentative)

section Combinatorics

variable {r : ℕ} (L : Finset (Fin (r - 1))) (t₀ : Fin (r - 1))

/-- The `J`-block of `rootHigh t₀` is a singleton when `J` omits `t₀` and the root after `t₀`. -/
theorem eq_rootHigh_of_kpBlock_erase_eq (hlast : ∀ c : Fin (r - 1), c.val = t₀.val + 1 → c ∉ L)
    {y : Fin r} (h : kpBlock (L.erase t₀) y = kpBlock (L.erase t₀) (rootHigh t₀)) :
    y = rootHigh t₀ := by
  rcases lt_trichotomy y (rootHigh t₀) with hlt | heq | hgt
  · exfalso
    have h' := (kpBlock_eq_iff_of_le (L.erase t₀) hlt.le).mp h t₀
      (by change y.val < t₀.val + 1 at hlt; omega)
      (by change t₀.val < t₀.val + 1; omega)
    exact (Finset.mem_erase.mp h').1 rfl
  · exact heq
  · exfalso
    have hr : t₀.val + 1 < r - 1 := by
      have := y.isLt; change t₀.val + 1 < y.val at hgt; omega
    have h' := (kpBlock_eq_iff_of_le (L.erase t₀) hgt.le).mp h.symm ⟨t₀.val + 1, hr⟩
      (by change t₀.val + 1 ≤ t₀.val + 1; omega) (by change t₀.val + 1 < y.val at hgt; exact hgt)
    exact hlast ⟨t₀.val + 1, hr⟩ rfl (Finset.mem_erase.mp h').2

/-- The `J`-blocks are the `L`-blocks with `rootHigh t₀` split off. -/
theorem kpBlock_erase_eq_iff (hlast : ∀ c : Fin (r - 1), c.val = t₀.val + 1 → c ∉ L)
    {x y : Fin r} :
    kpBlock (L.erase t₀) x = kpBlock (L.erase t₀) y ↔
      kpBlock L x = kpBlock L y ∧ (x = rootHigh t₀ ↔ y = rootHigh t₀) := by
  constructor
  · intro h
    refine ⟨kpBlock_eq_of_subset (Finset.erase_subset t₀ L) h, ?_⟩
    constructor
    · rintro rfl
      exact eq_rootHigh_of_kpBlock_erase_eq L t₀ hlast h.symm
    · rintro rfl
      exact eq_rootHigh_of_kpBlock_erase_eq L t₀ hlast h
  · rintro ⟨hL, hk⟩
    by_cases hx : x = rootHigh t₀
    · rw [hx, hk.mp hx]
    have hy : y ≠ rootHigh t₀ := fun hy => hx (hk.mpr hy)
    -- the claim for ordered coordinates
    have key : ∀ a b : Fin r, a ≤ b → kpBlock L a = kpBlock L b → a ≠ rootHigh t₀ →
        b ≠ rootHigh t₀ → kpBlock (L.erase t₀) a = kpBlock (L.erase t₀) b := by
      intro a b hab hLab ha hb
      rw [kpBlock_eq_iff_of_le _ hab]
      intro c hac hcb
      have hcL := (kpBlock_eq_iff_of_le L hab).mp hLab c hac hcb
      refine Finset.mem_erase.mpr ⟨?_, hcL⟩
      intro hct
      rw [hct] at hac hcb
      -- `a ≤ t₀ < b` and `b ≠ t₀ + 1`, so the root after `t₀` lies between them
      have hb' : t₀.val + 1 < b.val := by
        have : b.val ≠ t₀.val + 1 := fun h => hb (Fin.ext h)
        omega
      have hr : t₀.val + 1 < r - 1 := by have := b.isLt; omega
      exact hlast ⟨t₀.val + 1, hr⟩ rfl
        ((kpBlock_eq_iff_of_le L hab).mp hLab ⟨t₀.val + 1, hr⟩
          (by change a.val ≤ t₀.val + 1; omega) hb')
    rcases le_total x y with hxy | hyx
    · exact key x y hxy hL hx hy
    · exact (key y x hyx hL.symm hy hx).symm

/-- Two permutations that preserve the `L`-blocks, increase on the `J`-blocks and agree at
`rootHigh t₀` are equal. -/
theorem eq_of_kpBlock_erase_monotone (hlast : ∀ c : Fin (r - 1), c.val = t₀.val + 1 → c ∉ L)
    (u u' : Equiv.Perm (Fin r))
    (hu : ∀ a, kpBlock L (u a) = kpBlock L a) (hu' : ∀ a, kpBlock L (u' a) = kpBlock L a)
    (hmono : ∀ a b, kpBlock (L.erase t₀) a = kpBlock (L.erase t₀) b → a < b → u a < u b)
    (hmono' : ∀ a b, kpBlock (L.erase t₀) a = kpBlock (L.erase t₀) b → a < b → u' a < u' b)
    (hk : u (rootHigh t₀) = u' (rootHigh t₀)) : u = u' := by
  -- the image of a `J`-block under `u` lies in the image of that block under `u'`
  have himage : ∀ (v v' : Equiv.Perm (Fin r)), (∀ a, kpBlock L (v a) = kpBlock L a) →
      (∀ a, kpBlock L (v' a) = kpBlock L a) → v (rootHigh t₀) = v' (rootHigh t₀) →
      ∀ x y, kpBlock (L.erase t₀) y = kpBlock (L.erase t₀) x →
        ∃ y', kpBlock (L.erase t₀) y' = kpBlock (L.erase t₀) x ∧ v' y' = v y := by
    intro v v' hv hv' hvk x y hxy
    refine ⟨v'.symm (v y), ?_, by simp⟩
    rw [kpBlock_erase_eq_iff L t₀ hlast] at hxy ⊢
    refine ⟨?_, ?_⟩
    · have h1 := hv' (v'.symm (v y))
      rw [Equiv.apply_symm_apply] at h1
      rw [← h1, hv y, hxy.1]
    · rw [← hxy.2]
      constructor
      · intro h
        have h2 : v y = v (rootHigh t₀) := by
          rw [hvk, ← h, Equiv.apply_symm_apply]
        exact v.injective h2
      · intro h
        rw [h, hvk, Equiv.symm_apply_apply]
  by_contra hne
  have hex : ∃ x, u x ≠ u' x := by
    by_contra h
    push Not at h
    exact hne (Equiv.ext h)
  classical
  have hne' : (Finset.univ.filter fun z => u z ≠ u' z).Nonempty := by
    obtain ⟨z, hz⟩ := hex
    exact ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩⟩
  let x := Finset.min' (Finset.univ.filter fun z => u z ≠ u' z) hne'
  have hxmem := Finset.min'_mem (Finset.univ.filter fun z => u z ≠ u' z) hne'
  have hx : u x ≠ u' x := (Finset.mem_filter.mp hxmem).2
  have hmin : ∀ y, y < x → u y = u' y := by
    intro y hy
    by_contra h
    have := Finset.min'_le (Finset.univ.filter fun z => u z ≠ u' z) y
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    exact absurd hy (not_lt_of_ge this)
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · obtain ⟨y, hyx, hy⟩ := himage u u' hu hu' hk x x rfl
    rcases lt_trichotomy y x with h1 | h1 | h1
    · have := hmin y h1
      rw [← this] at hy
      exact absurd (u.injective hy) (ne_of_lt h1)
    · rw [h1] at hy
      exact hx hy.symm
    · have := hmono' x y hyx.symm h1
      rw [hy] at this
      exact absurd hlt (not_lt_of_gt this)
  · obtain ⟨y, hyx, hy⟩ := himage u' u hu' hu hk.symm x x rfl
    rcases lt_trichotomy y x with h1 | h1 | h1
    · have := hmin y h1
      rw [this] at hy
      exact absurd (u'.injective hy) (ne_of_lt h1)
    · rw [h1] at hy
      exact hx hy
    · have := hmono x y hyx.symm h1
      rw [hy] at this
      exact absurd hgt (not_lt_of_gt this)

omit t₀ in
/-- The inverse of a block permutation preserves the blocks. -/
theorem kpBlock_inv_apply_eq {w : Equiv.Perm (Fin r)} (hw : w ∈ Geometric.blockWeyl (kpRootShape r L))
    (a : Fin r) : kpBlock L (w⁻¹ a) = kpBlock L a := by
  have h2 := hw (w⁻¹ a)
  have h3 : w (w⁻¹ a) = a := by
    rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
  rw [h3] at h2
  exact h2.symm

/-- A permutation `w` in `KPLeviMinimalReps ∅ J L`, that is, minimal in `W_J \ W_L / W_∅`, is
determined by `w⁻¹ (rootHigh t₀)`. -/
theorem kpLeviMinimalReps_erase_injective (hlast : ∀ c : Fin (r - 1), c.val = t₀.val + 1 → c ∉ L)
    {w w' : KPLeviMinimalReps (∅ : Finset (Fin (r - 1))) (L.erase t₀) L}
    (h : w.val⁻¹ (rootHigh t₀) = w'.val⁻¹ (rootHigh t₀)) : w = w' := by
  have hL : ∀ (v : KPLeviMinimalReps (∅ : Finset (Fin (r - 1))) (L.erase t₀) L) a,
      kpBlock L (v.val⁻¹ a) = kpBlock L a := by
    intro v a
    have h1 : v.val ∈ Geometric.blockWeyl (kpRootShape r L) := v.property.2
    have h2 := h1 (v.val⁻¹ a)
    have h3 : v.val (v.val⁻¹ a) = a := by
      rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
    rw [h3] at h2
    exact h2.symm
  have hmono : ∀ (v : KPLeviMinimalReps (∅ : Finset (Fin (r - 1))) (L.erase t₀) L) a b,
      kpBlock (L.erase t₀) a = kpBlock (L.erase t₀) b → a < b → v.val⁻¹ a < v.val⁻¹ b :=
    fun v a b hab hlt => IsMinimalRepresentative.inv_lt_of_lt v.property.1 hab hlt
  have := eq_of_kpBlock_erase_monotone L t₀ hlast w.val⁻¹ w'.val⁻¹ (hL w) (hL w')
    (hmono w) (hmono w') h
  exact Subtype.ext (inv_injective this)

end Combinatorics

section Matrices

variable {r : ℕ} {F : Type*} [Field F]

/-- The matrices whose inverse has a nonzero entry before column `c` in row `k`. -/
def RowPrefix (k : Fin r) (c : ℕ) : Set (GeneralLinear r F) :=
  {g | ∃ j : Fin r, j.val < c ∧ (g⁻¹ : GeneralLinear r F) k j ≠ 0}

/-- Multiplying on the right by an upper triangular matrix keeps a zero row prefix zero. -/
theorem rowPrefix_zero_mul_upper (A U : Matrix (Fin r) (Fin r) F) (k : Fin r) (c : ℕ)
    (hU : ∀ i j : Fin r, j < i → U i j = 0) (hA : ∀ j : Fin r, j.val < c → A k j = 0) :
    ∀ j : Fin r, j.val < c → (A * U) k j = 0 := by
  intro j hj
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro i _
  rcases le_or_gt i j with hij | hij
  · rw [hA i (lt_of_le_of_lt (Fin.le_def.mp hij) hj), zero_mul]
  · rw [hU i j hij, mul_zero]

theorem upper_of_mem_kpParabolic_empty {b : GeneralLinear r F}
    (hb : b ∈ (kpRootShape r ∅).parabolic F) : ∀ i j : Fin r, j < i → b i j = 0 := by
  intro i j hji
  rw [mem_kpParabolic_iff] at hb
  apply hb
  apply kpBlock_lt_of_lt_of_ne _ hji
  intro h
  have := (kpBlock_eq_iff_of_le (∅ : Finset (Fin (r - 1))) hji.le).mp h
    ⟨j.val, by have := i.isLt; change j.val < i.val at hji; omega⟩ le_rfl hji
  simp at this

/-- Left multiplication by an upper triangular matrix preserves the row-prefix sets. -/
theorem mul_mem_rowPrefix_iff {b : GeneralLinear r F} (hb : b ∈ (kpRootShape r ∅).parabolic F)
    (g : GeneralLinear r F) (k : Fin r) (c : ℕ) :
    b * g ∈ RowPrefix k c ↔ g ∈ RowPrefix k c := by
  have hb' : b⁻¹ ∈ (kpRootShape r ∅).parabolic F := inv_mem hb
  have h1 : ((b * g)⁻¹ : GeneralLinear r F) = g⁻¹ * b⁻¹ := mul_inv_rev b g
  constructor
  · rintro ⟨j, hj, hne⟩
    by_contra hg
    simp only [RowPrefix, Set.mem_ofPred_eq, not_exists, not_and, not_not] at hg
    apply hne
    rw [h1, Units.val_mul]
    exact rowPrefix_zero_mul_upper _ _ k c (upper_of_mem_kpParabolic_empty hb') hg j hj
  · rintro ⟨j, hj, hne⟩
    by_contra hg
    simp only [RowPrefix, Set.mem_ofPred_eq, not_exists, not_and, not_not] at hg
    apply hne
    have h2 : ((g⁻¹ : GeneralLinear r F) : Matrix (Fin r) (Fin r) F) =
        (((b * g)⁻¹ : GeneralLinear r F) : Matrix (Fin r) (Fin r) F) * (b : Matrix _ _ F) := by
      rw [h1, Units.val_mul, mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one,
        mul_one]
    rw [h2]
    exact rowPrefix_zero_mul_upper _ _ k c (upper_of_mem_kpParabolic_empty hb) hg j hj

/-- The inverse of the permutation matrix of `w` lies in `RowPrefix k c` exactly when
`w⁻¹ k < c`: since `RowPrefix` tests the inverse of its argument, this inspects row `k` of the
permutation matrix itself, whose nonzero entry is in column `w⁻¹ k`. -/
theorem permutation_inv_mem_rowPrefix_iff (w : Equiv.Perm (Fin r)) (k : Fin r) (c : ℕ) :
    (permutation r F w)⁻¹ ∈ RowPrefix k c ↔ (w⁻¹ k).val < c := by
  simp only [RowPrefix, Set.mem_ofPred_eq, inv_inv, GeneralLinear.permutation_entry]
  constructor
  · rintro ⟨j, hj, hne⟩
    split_ifs at hne with h
    · rw [← h, ← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]
      exact hj
    · exact absurd rfl hne
  · intro h
    refine ⟨w⁻¹ k, h, ?_⟩
    rw [ite_eq_left_iff.mpr (fun h => absurd (by rw [← Equiv.Perm.mul_apply, mul_inv_cancel,
      Equiv.Perm.one_apply]) h)]
    exact one_ne_zero

/-- If row `k` of `q⁻¹` vanishes off the diagonal, right multiplication by `q` preserves the
row-`k` prefix sets. -/
theorem mul_mem_rowPrefix_iff_of_row (g q : GeneralLinear r F) (k : Fin r) (c : ℕ)
    (hq : ∀ i, i ≠ k → (q⁻¹ : GeneralLinear r F) k i = 0) :
    g * q ∈ RowPrefix k c ↔ g ∈ RowPrefix k c := by
  have hrow : ∀ j, ((g * q)⁻¹ : GeneralLinear r F) k j =
      (q⁻¹ : GeneralLinear r F) k k * (g⁻¹ : GeneralLinear r F) k j := by
    intro j
    rw [mul_inv_rev, Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single k]
    · intro i _ hik
      rw [hq i hik, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ k) h
  have hlam : (q⁻¹ : GeneralLinear r F) k k ≠ 0 := by
    intro h0
    have h1 : ((q⁻¹ * q : GeneralLinear r F) : Matrix (Fin r) (Fin r) F) k k = 1 := by
      rw [inv_mul_cancel, Units.val_one, Matrix.one_apply_eq]
    rw [Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single k] at h1
    · rw [h0, zero_mul] at h1
      exact zero_ne_one h1
    · intro i _ hik
      rw [hq i hik, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ k) h
  simp only [RowPrefix, Set.mem_ofPred_eq, hrow, ne_eq, mul_eq_zero, hlam, false_or]

/-- A row of an invertible matrix is not zero. -/
theorem exists_ne_zero_row (g : GeneralLinear r F) (k : Fin r) : ∃ j, g k j ≠ 0 := by
  by_contra h
  push Not at h
  have h1 : ((g * g⁻¹ : GeneralLinear r F) : Matrix (Fin r) (Fin r) F) k k = 1 := by
    rw [mul_inv_cancel, Units.val_one, Matrix.one_apply_eq]
  rw [Units.val_mul, Matrix.mul_apply] at h1
  simp only [h, zero_mul, Finset.sum_const_zero] at h1
  exact zero_ne_one h1

/-- If row `k` of `q⁻¹` is supported on `{k', k}` and rows `k'` and `k` of `g⁻¹` have their unique
nonzero entries at `p + 1` and `p`, respectively, then row `k` of `(g * q)⁻¹` has a nonzero entry
before column `p + 2` and vanishes before column `p`: `g * q` lies in `RowPrefix k (p + 2)` and not
in `RowPrefix k p`. -/
theorem mul_mem_rowPrefix_of_two_rows (g q : GeneralLinear r F) (k k' : Fin r) (hkk' : k' ≠ k)
    (p : ℕ) (hrow : ∀ i, i ≠ k' → i ≠ k → (q⁻¹ : GeneralLinear r F) k i = 0)
    (hg' : ∀ j, (g⁻¹ : GeneralLinear r F) k' j ≠ 0 ↔ j.val = p + 1)
    (hg : ∀ j, (g⁻¹ : GeneralLinear r F) k j ≠ 0 ↔ j.val = p) :
    g * q ∈ RowPrefix k (p + 2) ∧ g * q ∉ RowPrefix k p := by
  have hentry : ∀ j, ((g * q)⁻¹ : GeneralLinear r F) k j =
      (q⁻¹ : GeneralLinear r F) k k' * (g⁻¹ : GeneralLinear r F) k' j +
        (q⁻¹ : GeneralLinear r F) k k * (g⁻¹ : GeneralLinear r F) k j := by
    intro j
    rw [mul_inv_rev, Units.val_mul, Matrix.mul_apply,
      ← Finset.sum_subset (Finset.subset_univ {k', k})]
    · rw [Finset.sum_pair hkk']
    · intro i _ hi
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      rw [hrow i hi.1 hi.2, zero_mul]
  constructor
  · by_cases hkk : (q⁻¹ : GeneralLinear r F) k k = 0
    · -- then the `k'` coefficient is nonzero
      obtain ⟨i, hi⟩ := exists_ne_zero_row (q⁻¹) k
      have hik' : i = k' := by
        by_contra h
        by_cases hik : i = k
        · exact hi (hik ▸ hkk)
        · exact hi (hrow i h hik)
      obtain ⟨j₁, hj₁⟩ := exists_ne_zero_row (g⁻¹) k'
      refine ⟨j₁, by rw [(hg' j₁).mp hj₁]; omega, ?_⟩
      rw [hentry, hkk, zero_mul, add_zero, ← hik']
      exact mul_ne_zero hi (hik' ▸ hj₁)
    · obtain ⟨j₀, hj₀⟩ := exists_ne_zero_row (g⁻¹) k
      have hp := (hg j₀).mp hj₀
      refine ⟨j₀, by omega, ?_⟩
      have hz : (g⁻¹ : GeneralLinear r F) k' j₀ = 0 := by
        by_contra h
        have := (hg' j₀).mp h
        omega
      rw [hentry, hz, mul_zero, zero_add]
      exact mul_ne_zero hkk hj₀
  · rintro ⟨j, hj, hne⟩
    apply hne
    have h1 : (g⁻¹ : GeneralLinear r F) k' j = 0 := by
      by_contra h
      have := (hg' j).mp h
      omega
    have h2 : (g⁻¹ : GeneralLinear r F) k j = 0 := by
      by_contra h
      have := (hg j).mp h
      omega
    rw [hentry, h1, h2, mul_zero, mul_zero, add_zero]

theorem permutation_inv_inv_apply_ne_zero_iff (v : Equiv.Perm (Fin r)) (k j : Fin r) :
    (((permutation r F v)⁻¹)⁻¹ : GeneralLinear r F) k j ≠ 0 ↔ j = v⁻¹ k := by
  rw [inv_inv, GeneralLinear.permutation_entry]
  constructor
  · intro h
    by_contra hj
    apply h
    rw [ite_eq_right_iff]
    intro hv
    exact absurd (by rw [← hv, ← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]) hj
  · rintro rfl
    rw [ite_eq_left_iff.mpr (fun h => absurd (by rw [← Equiv.Perm.mul_apply, mul_inv_cancel,
      Equiv.Perm.one_apply]) h)]
    exact one_ne_zero

end Matrices

section RowConditions

variable {r : ℕ} {F : Type*} [Field F] (L : Finset (Fin (r - 1))) (t₀ : Fin (r - 1))

/-- In the parabolic for `J = L \ {t₀}` inside the Levi of `L`, row `rootHigh t₀` vanishes off the
diagonal. -/
theorem row_eq_zero_of_mem_parabolic_erase
    (hlast : ∀ c : Fin (r - 1), c.val = t₀.val + 1 → c ∉ L) {q : GeneralLinear r F}
    (hqP : q ∈ (kpRootShape r (L.erase t₀)).parabolic F)
    (hqL : q ∈ (kpRootShape r L).leviSubgroup F) :
    ∀ i, i ≠ rootHigh t₀ → q (rootHigh t₀) i = 0 := by
  intro i hi
  rcases lt_or_gt_of_ne hi with hlt | hgt
  · rw [mem_kpParabolic_iff] at hqP
    apply hqP
    apply kpBlock_lt_of_lt_of_ne _ hlt
    intro h
    exact hi (eq_rootHigh_of_kpBlock_erase_eq L t₀ hlast h)
  · rw [mem_kpLevi_iff] at hqL
    apply hqL
    intro h
    have hr : t₀.val + 1 < r - 1 := by
      have := i.isLt; change t₀.val + 1 < i.val at hgt; omega
    exact hlast ⟨t₀.val + 1, hr⟩ rfl ((kpBlock_eq_iff_of_le L hgt.le).mp h
      ⟨t₀.val + 1, hr⟩ (by change t₀.val + 1 ≤ t₀.val + 1; omega) hgt)

theorem mul_mem_rowPrefix_iff_of_mem_parabolic_erase
    (hlast : ∀ c : Fin (r - 1), c.val = t₀.val + 1 → c ∉ L) (g : GeneralLinear r F)
    {q : GeneralLinear r F} (hqP : q ∈ (kpRootShape r (L.erase t₀)).parabolic F)
    (hqL : q ∈ (kpRootShape r L).leviSubgroup F) (c : ℕ) :
    g * q ∈ RowPrefix (rootHigh t₀) c ↔ g ∈ RowPrefix (rootHigh t₀) c :=
  mul_mem_rowPrefix_iff_of_row g q _ c
    (row_eq_zero_of_mem_parabolic_erase L t₀ hlast (inv_mem hqP) (inv_mem hqL))

/-- In the parabolic for `{t₀}` inside the Levi of `L`, row `rootHigh t₀` vanishes outside the
two coordinates of `t₀`. -/
theorem row_eq_zero_of_mem_parabolic_singleton
    (hlast : ∀ c : Fin (r - 1), c.val = t₀.val + 1 → c ∉ L) {q : GeneralLinear r F}
    (hqP : q ∈ (kpRootShape r {t₀}).parabolic F)
    (hqL : q ∈ (kpRootShape r L).leviSubgroup F) :
    ∀ i, i ≠ rootLow t₀ → i ≠ rootHigh t₀ → q (rootHigh t₀) i = 0 := by
  intro i hlow hi
  rcases lt_or_gt_of_ne hi with hlt | hgt
  · have hlt' : i.val < t₀.val := by
      have h1 : i.val ≠ t₀.val := fun h => hlow (Fin.ext h)
      change i.val < t₀.val + 1 at hlt
      omega
    rw [mem_kpParabolic_iff] at hqP
    apply hqP
    apply kpBlock_lt_of_lt_of_ne _ hlt
    intro h
    have hc := (kpBlock_eq_iff_of_le ({t₀} : Finset (Fin (r - 1))) hlt.le).mp h
      ⟨i.val, by have := t₀.isLt; omega⟩ le_rfl (by change i.val < t₀.val + 1; omega)
    rw [Finset.mem_singleton] at hc
    have := congrArg Fin.val hc
    simp only at this
    omega
  · rw [mem_kpLevi_iff] at hqL
    apply hqL
    intro h
    have hr : t₀.val + 1 < r - 1 := by
      have := i.isLt; change t₀.val + 1 < i.val at hgt; omega
    exact hlast ⟨t₀.val + 1, hr⟩ rfl ((kpBlock_eq_iff_of_le L hgt.le).mp h
      ⟨t₀.val + 1, hr⟩ (by change t₀.val + 1 ≤ t₀.val + 1; omega) hgt)

end RowConditions

section Cover

open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (L : Finset (Fin (r - 1))) (t₀ : Fin (r - 1))

/-- The points of `B̃ \ M̃_L` whose representatives have a nonzero entry before column `c` in
row `rootHigh t₀` of their inverse. -/
def chainPrefix (c : ℕ) :
    Set (Induction.LeftQuotient ((kpStandardParabolic σ ∅).subgroupOf (kpStandardLevi σ L))) :=
  Induction.quotientMap _ '' {g | projection σ (g : σ.Extension) ∈ RowPrefix (rootHigh t₀) c}

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem quotientMap_mem_chainPrefix_iff (c : ℕ) (g : kpStandardLevi σ L) :
    Induction.quotientMap _ g ∈ chainPrefix σ L t₀ c ↔
      projection σ (g : σ.Extension) ∈ RowPrefix (rootHigh t₀) c := by
  constructor
  · rintro ⟨g', hg', hgg'⟩
    have h := QuotientGroup.rightRel_apply.mp (Quotient.exact hgg')
    have hb : projection σ ((g * g'⁻¹ : kpStandardLevi σ L) : σ.Extension) ∈
        (kpRootShape r ∅).parabolic F := h
    have hg : (g : σ.Extension) = ((g * g'⁻¹ : kpStandardLevi σ L) : σ.Extension) * g' := by
      simp
    rw [hg, map_mul, mul_mem_rowPrefix_iff hb]
    exact hg'
  · intro h
    exact ⟨g, h, rfl⟩

variable (D : LocalSplitData (projection σ))

theorem isOpen_chainPrefix (c : ℕ) :
    letI : TopologicalSpace σ.Extension := D.topology
    IsOpen (chainPrefix σ L t₀ c) := by
  let : TopologicalSpace σ.Extension := D.topology
  have : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  apply (QuotientIntegration.leftQuotient_isOpenQuotientMap _).isOpenMap
  have hcont : ∀ j : Fin r, Continuous (fun g : kpStandardLevi σ L =>
      ((projection σ (g : σ.Extension))⁻¹ : GeneralLinear r F) (rootHigh t₀) j) := by
    intro j
    have hp : Continuous (fun g : kpStandardLevi σ L => projection σ (g : σ.Extension)) :=
      D.continuous_projection.comp continuous_subtype_val
    exact (Units.continuous_coe_inv.comp hp).matrix_elem (rootHigh t₀) j
  have heq : {g : kpStandardLevi σ L | projection σ (g : σ.Extension) ∈
      RowPrefix (rootHigh t₀) c} = ⋃ j : Fin r, ⋃ (_ : j.val < c),
        (fun g : kpStandardLevi σ L =>
          ((projection σ (g : σ.Extension))⁻¹ : GeneralLinear r F) (rootHigh t₀) j) ⁻¹' {0}ᶜ := by
    ext g
    simp [RowPrefix]
  rw [heq]
  exact isOpen_iUnion fun j => isOpen_iUnion fun _ =>
    isOpen_compl_singleton.preimage (hcont j)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- The orbit of the inverse lift of a minimal representative `w` lies in the prefix set for `c`
exactly when `w⁻¹ (rootHigh t₀) < c`. -/
theorem mem_chainPrefix_iff_of_mem_cosetOrbit
    (hlast : ∀ c : Fin (r - 1), c.val = t₀.val + 1 → c ∉ L)
    (w : KPLeviMinimalReps (∅ : Finset (Fin (r - 1))) (L.erase t₀) L)
    {x : Induction.LeftQuotient ((kpStandardParabolic σ ∅).subgroupOf (kpStandardLevi σ L))}
    (hx : x ∈ Geometric.cosetOrbit ((kpStandardParabolic σ ∅).subgroupOf (kpStandardLevi σ L))
      ((kpStandardParabolic σ (L.erase t₀)).subgroupOf (kpStandardLevi σ L))
      (kpLeviRepresentative σ ∅ (L.erase t₀) L w)) (c : ℕ) :
    x ∈ chainPrefix σ L t₀ c ↔ (w.val⁻¹ (rootHigh t₀)).val < c := by
  obtain ⟨q, rfl⟩ := hx
  rw [quotientMap_mem_chainPrefix_iff]
  have hqP : projection σ ((q : kpStandardLevi σ L) : σ.Extension) ∈
      (kpRootShape r (L.erase t₀)).parabolic F := q.2
  have hqL : projection σ ((q : kpStandardLevi σ L) : σ.Extension) ∈
      (kpRootShape r L).leviSubgroup F := (q : kpStandardLevi σ L).2
  have hproj : projection σ (((kpLeviRepresentative σ ∅ (L.erase t₀) L w)⁻¹ *
      (q : kpStandardLevi σ L) : kpStandardLevi σ L) : σ.Extension) =
      (permutation r F w.val)⁻¹ * projection σ ((q : kpStandardLevi σ L) : σ.Extension) := by
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, kpLeviRepresentative,
      projection_kpPermutationLift]
  rw [hproj, mul_mem_rowPrefix_iff_of_mem_parabolic_erase L t₀ hlast _ hqP hqL,
    permutation_inv_mem_rowPrefix_iff]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- For `v ∈ W_L` with `v⁻¹ (rootHigh t₀) = p` and `v⁻¹ (rootLow t₀) = p + 1`, the right
`P̃_{t₀}`-translates of a lift of `(perm v)⁻¹` lie in the prefix set for `p + 2` and not in the
prefix set for `p`. -/
theorem mem_chainPrefix_of_two_rows
    (hlast : ∀ c : Fin (r - 1), c.val = t₀.val + 1 → c ∉ L) (v : Equiv.Perm (Fin r)) (p : ℕ)
    (hvk : (v⁻¹ (rootHigh t₀)).val = p) (hvk' : (v⁻¹ (rootLow t₀)).val = p + 1)
    (g : kpStandardLevi σ L) (hg : projection σ (g : σ.Extension) = (permutation r F v)⁻¹)
    (q : kpStandardLevi σ L)
    (hq : (q : σ.Extension) ∈ kpStandardParabolic σ ({t₀} : Finset (Fin (r - 1)))) :
    Induction.quotientMap _ (g * q) ∈ chainPrefix σ L t₀ (p + 2) ∧
      Induction.quotientMap _ (g * q) ∉ chainPrefix σ L t₀ p := by
  rw [quotientMap_mem_chainPrefix_iff, quotientMap_mem_chainPrefix_iff, Subgroup.coe_mul,
    map_mul, hg]
  have hkk' : rootLow t₀ ≠ rootHigh t₀ := fun h => by
    have := congrArg Fin.val h
    simp [rootLow, rootHigh] at this
  apply mul_mem_rowPrefix_of_two_rows _ _ (rootHigh t₀) (rootLow t₀) hkk' p
  · intro i hi1 hi2
    exact row_eq_zero_of_mem_parabolic_singleton L t₀ hlast (inv_mem hq) (inv_mem q.2) i hi1 hi2
  · intro j
    rw [permutation_inv_inv_apply_ne_zero_iff, ← hvk']
    exact ⟨fun h => by rw [h], fun h => Fin.ext h⟩
  · intro j
    rw [permutation_inv_inv_apply_ne_zero_iff, ← hvk]
    exact ⟨fun h => by rw [h], fun h => Fin.ext h⟩

end Cover

section Chain

open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)
  (L : Finset (Fin (r - 1))) (t₀ : Fin (r - 1))

include hn in
/-- **The chain of `(B̃, P̃_J)`-orbits.** For `J = L \ {t₀}` with `t₀` the last root of its
`L`-block, the orbits of `(P̃_∅ ∩ M̃_L) \ M̃_L / (P̃_J ∩ M̃_L)` can be ordered by the position
`w⁻¹ (rootHigh t₀)` of their minimal representatives `w`. The positions of consecutive orbits are
consecutive, and the union of the first `j` orbits is the prefix set of the `j`-th position. -/
theorem exists_kpLevi_chainOrderedDoubleCosets
    (hlast : ∀ c : Fin (r - 1), c.val = t₀.val + 1 → c ∉ L) :
    letI : TopologicalSpace σ.Extension := D.topology
    ∃ (m : ℕ) (e : Fin m → KPLeviMinimalReps (∅ : Finset (Fin (r - 1))) (L.erase t₀) L)
      (t : Geometric.OrderedDoubleCosets
        ((kpStandardParabolic σ ∅).subgroupOf (kpStandardLevi σ L))
        ((kpStandardParabolic σ (L.erase t₀)).subgroupOf (kpStandardLevi σ L)) m),
      (∀ i, t.representative i = kpLeviRepresentative σ ∅ (L.erase t₀) L (e i)) ∧
      (∀ i : Fin m, t.initialOrbits i.castSucc =
        chainPrefix σ L t₀ ((e i).val⁻¹ (rootHigh t₀)).val) ∧
      (∀ i j : Fin m, j.val = i.val + 1 →
        ((e j).val⁻¹ (rootHigh t₀)).val = ((e i).val⁻¹ (rootHigh t₀)).val + 1) := by
  let : TopologicalSpace σ.Extension := D.topology
  classical
  obtain ⟨m, e, t, ht⟩ := exists_kpLevi_orderedDoubleCosets σ D hn
    (Finset.empty_subset L) (Finset.erase_subset t₀ L)
  set k := rootHigh t₀
  let B' : Subgroup (kpStandardLevi σ L) :=
    (kpStandardParabolic σ ∅).subgroupOf (kpStandardLevi σ L)
  let Q' : Subgroup (kpStandardLevi σ L) :=
    (kpStandardParabolic σ (L.erase t₀)).subgroupOf (kpStandardLevi σ L)
  let pos : Fin m → Fin r := fun i => (e i).val⁻¹ k
  have hpos_inj : Function.Injective pos := fun i j h =>
    e.injective (kpLeviMinimalReps_erase_injective L t₀ hlast h)
  -- orbit membership and prefix sets
  have horbit : ∀ (i : Fin m) x, x ∈ Geometric.cosetOrbit B' Q' (t.representative i) →
      ∀ c, x ∈ chainPrefix σ L t₀ c ↔ (pos i).val < c := by
    intro i x hx c
    rw [ht i] at hx
    exact mem_chainPrefix_iff_of_mem_cosetOrbit σ L t₀ hlast (e i) hx c
  have huniq : ∀ (i j : Fin m) x, x ∈ Geometric.cosetOrbit B' Q' (t.representative i) →
      x ∈ Geometric.cosetOrbit B' Q' (t.representative j) → i = j := by
    intro i j x hi hj
    by_contra hij
    exact Set.disjoint_left.mp (t.disjoint hij) hi hj
  -- the positions, sorted
  let P : Finset (Fin r) := Finset.univ.image pos
  have hP : P.card = m := by
    rw [Finset.card_image_of_injective _ hpos_inj, Finset.card_univ, Fintype.card_fin]
  let emb := P.orderEmbOfFin hP
  have hemb : ∀ j, ∃ i, pos i = emb j := by
    intro j
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp (P.orderEmbOfFin_mem hP j)
    exact ⟨i, hi⟩
  choose π hπ using hemb
  have hπ_inj : Function.Injective π := by
    intro j j' h
    apply emb.injective
    rw [← hπ, ← hπ, h]
  have hπ_surj : Function.Surjective π := Finite.surjective_of_injective hπ_inj
  -- membership in the reordered initial unions
  have hinit : ∀ (c : ℕ) x, (∃ j : Fin m, j.val < c ∧
      x ∈ Geometric.cosetOrbit B' Q' (t.representative (π j))) ↔
      ∃ j : Fin m, j.val < c ∧ ∀ j' : Fin m,
        x ∈ Geometric.cosetOrbit B' Q' (t.representative (π j')) → j' = j := by
    intro c x
    constructor
    · rintro ⟨j, hj, hx⟩
      exact ⟨j, hj, fun j' hx' => hπ_inj (huniq _ _ x hx' hx)⟩
    · rintro ⟨j, hj, hx⟩
      obtain ⟨i, hi⟩ := t.covers x
      obtain ⟨j', rfl⟩ := hπ_surj i
      exact ⟨j', (hx j' hi) ▸ hj, hi⟩
  have hprefix : ∀ (c : Fin m) x, (∃ j : Fin m, j.val < c.val ∧
      x ∈ Geometric.cosetOrbit B' Q' (t.representative (π j))) ↔
      x ∈ chainPrefix σ L t₀ (emb c).val := by
    intro c x
    obtain ⟨i, hi⟩ := t.covers x
    obtain ⟨j₀, rfl⟩ := hπ_surj i
    rw [horbit _ x hi, hπ]
    constructor
    · rintro ⟨j, hj, hx⟩
      rw [hπ_inj (huniq _ _ x hi hx)]
      exact emb.strictMono (Fin.lt_def.mpr hj)
    · intro h
      exact ⟨j₀, Fin.lt_def.mp (emb.strictMono.lt_iff_lt.mp h), hi⟩
  let t' : Geometric.OrderedDoubleCosets
      ((kpStandardParabolic σ ∅).subgroupOf (kpStandardLevi σ L))
      ((kpStandardParabolic σ (L.erase t₀)).subgroupOf (kpStandardLevi σ L)) m :=
    { representative := fun j => t.representative (π j)
      covers := by
        intro x
        obtain ⟨i, hi⟩ := t.covers x
        obtain ⟨j, rfl⟩ := hπ_surj i
        exact ⟨j, hi⟩
      disjoint := by
        intro j j' hjj'
        exact t.disjoint (hπ_inj.ne hjj')
      initial_open := by
        intro c
        by_cases hc : c.val < m
        · have heq : {x | ∃ j : Fin m, j.val < c.val ∧
              x ∈ Geometric.cosetOrbit B' Q' (t.representative (π j))} =
              chainPrefix σ L t₀ (emb ⟨c.val, hc⟩).val := by
            ext x
            exact hprefix ⟨c.val, hc⟩ x
          rw [heq]
          exact isOpen_chainPrefix σ L t₀ D _
        · have heq : {x | ∃ j : Fin m, j.val < c.val ∧
              x ∈ Geometric.cosetOrbit B' Q' (t.representative (π j))} = Set.univ := by
            ext x
            simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
            obtain ⟨i, hi⟩ := t.covers x
            obtain ⟨j, rfl⟩ := hπ_surj i
            exact ⟨j, by omega, hi⟩
          rw [heq]
          exact isOpen_univ }
  refine ⟨m, fun j => e (π j), t', fun j => ht (π j), ?_, ?_⟩
  · intro j
    ext x
    change (∃ j' : Fin m, j'.val < j.val ∧ _) ↔ _
    rw [hprefix j x, ← hπ j]
  · -- the positions form the `L`-block of `rootHigh t₀`
    have hB0sub : ∀ i, kpBlock L (pos i) = kpBlock L k := fun i =>
      kpBlock_inv_apply_eq L (e i).property.2 k
    have hB0sup : ∀ p : Fin r, kpBlock L p = kpBlock L k → ∃ i, pos i = p := by
      intro p hp
      have hmem : kpPermutationLift σ (Equiv.swap p k) ∈ kpStandardLevi σ L := by
        rw [mem_kpStandardLevi, projection_kpPermutationLift]
        exact permutation_mem_kpLevi_of_mem_blockWeyl L ((swap_mem_blockWeyl_iff L p k).mpr hp)
      obtain ⟨i, hi⟩ := t.covers (Induction.quotientMap B' ⟨_, hmem⟩)
      refine ⟨i, ?_⟩
      have hc : ∀ c : ℕ, (pos i).val < c ↔ p.val < c := by
        intro c
        rw [← horbit i _ hi c, quotientMap_mem_chainPrefix_iff]
        have hsw : projection σ (kpPermutationLift σ (Equiv.swap p k)) =
            (permutation r F (Equiv.swap p k))⁻¹ := by
          rw [projection_kpPermutationLift, ← map_inv, Equiv.swap_inv]
        change projection σ (kpPermutationLift σ (Equiv.swap p k)) ∈ _ ↔ _
        rw [hsw, permutation_inv_mem_rowPrefix_iff, Equiv.swap_inv, Equiv.swap_apply_right]
      apply Fin.ext
      apply le_antisymm
      · exact Nat.lt_succ_iff.mp ((hc (p.val + 1)).mpr (Nat.lt_succ_self _))
      · exact Nat.lt_succ_iff.mp ((hc ((pos i).val + 1)).mp (Nat.lt_succ_self _))
    intro i j hij
    change (pos (π j)).val = (pos (π i)).val + 1
    rw [hπ, hπ]
    have hlt : emb i < emb j := emb.strictMono (Fin.lt_def.mpr (by omega))
    by_contra hne
    have hlt' : (emb i).val + 1 < (emb j).val := by
      have := Fin.lt_def.mp hlt
      omega
    let x : Fin r := ⟨(emb i).val + 1, by have := (emb j).isLt; omega⟩
    have hbi : kpBlock L (emb i) = kpBlock L k := by rw [← hπ]; exact hB0sub _
    have hbj : kpBlock L (emb j) = kpBlock L k := by rw [← hπ]; exact hB0sub _
    have hx : kpBlock L x = kpBlock L k := by
      rw [← hbi]
      exact (kpBlock_eq_of_between L (show emb i ≤ x from Fin.le_def.mpr (by simp [x]))
        (show x ≤ emb j from Fin.le_def.mpr (by simp only [x]; omega))
        (hbi.trans hbj.symm)).symm
    obtain ⟨i', hi'⟩ := hB0sup x hx
    have hxP : x ∈ (P : Set (Fin r)) := by
      rw [← hi']
      exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    rw [← P.range_orderEmbOfFin hP] at hxP
    obtain ⟨j'', hj''⟩ := hxP
    have h1 : i < j'' := emb.strictMono.lt_iff_lt.mp (by
      change emb i < emb j''
      rw [hj'']
      exact Fin.lt_def.mpr (by simp [x]))
    have h2 : j'' < j := emb.strictMono.lt_iff_lt.mp (by
      change emb j'' < emb j
      rw [hj'']
      exact Fin.lt_def.mpr (by simp only [x]; omega))
    have := Fin.lt_def.mp h1
    have := Fin.lt_def.mp h2
    omega

/-- For consecutive positions `p, p + 1 ≤ rootHigh t₀` in the `L`-block of `rootHigh t₀`, some
orbit of any ordered `(P̃_∅ ∩ M̃_L, P̃_{t₀} ∩ M̃_L)`-cover lies in the prefix set for `p + 2` and
misses the prefix set for `p`. -/
theorem exists_kpLevi_adjacentOrbit
    (hlast : ∀ c : Fin (r - 1), c.val = t₀.val + 1 → c ∉ L) (ht₀ : t₀ ∈ L) (p : ℕ)
    (hp : p + 1 ≤ (rootHigh t₀).val)
    (hpB : ∀ x : Fin r, (x.val = p ∨ x.val = p + 1) → kpBlock L x = kpBlock L (rootHigh t₀))
    {m₂ : ℕ}
    (t₂ : letI : TopologicalSpace σ.Extension := D.topology
      Geometric.OrderedDoubleCosets
        ((kpStandardParabolic σ ∅).subgroupOf (kpStandardLevi σ L))
        ((kpStandardParabolic σ {t₀}).subgroupOf (kpStandardLevi σ L)) m₂) :
    letI : TopologicalSpace σ.Extension := D.topology
    ∃ i : Fin m₂, ∀ x ∈ Geometric.cosetOrbit
        ((kpStandardParabolic σ ∅).subgroupOf (kpStandardLevi σ L))
        ((kpStandardParabolic σ {t₀}).subgroupOf (kpStandardLevi σ L)) (t₂.representative i),
      x ∈ chainPrefix σ L t₀ (p + 2) ∧ x ∉ chainPrefix σ L t₀ p := by
  let : TopologicalSpace σ.Extension := D.topology
  classical
  set k := rootHigh t₀
  set k' := rootLow t₀
  have hk'k : k'.val + 1 = k.val := rfl
  let P₀ : Fin r := ⟨p, by have := k.isLt; omega⟩
  let P₁ : Fin r := ⟨p + 1, by have := k.isLt; omega⟩
  have hP₀ : kpBlock L P₀ = kpBlock L k := hpB P₀ (Or.inl rfl)
  have hP₁ : kpBlock L P₁ = kpBlock L k := hpB P₁ (Or.inr rfl)
  have hk' : kpBlock L k' = kpBlock L k := (kpBlock_root_eq_iff L t₀).mpr ht₀
  -- the permutation `u = v⁻¹` with `u k = p` and `u k' = p + 1`
  obtain ⟨u, hu, huk, huk'⟩ : ∃ u : Equiv.Perm (Fin r),
      u ∈ Geometric.blockWeyl (kpRootShape r L) ∧ u k = P₀ ∧ u k' = P₁ := by
    by_cases hpk : p + 1 = k.val
    · refine ⟨Equiv.swap k' k, (swap_mem_blockWeyl_iff L k' k).mpr hk', ?_, ?_⟩
      · rw [Equiv.swap_apply_right]
        exact Fin.ext (by change k'.val = p; omega)
      · rw [Equiv.swap_apply_left]
        exact Fin.ext (by change k.val = p + 1; omega)
    · have hkP₀ : k ≠ P₀ := fun h => by have := congrArg Fin.val h; change k.val = p at this; omega
      have hkP₁ : k ≠ P₁ := fun h => by
        have := congrArg Fin.val h; change k.val = p + 1 at this; omega
      have hk'k : k' ≠ k := fun h => by have := congrArg Fin.val h; change k'.val = k.val at this; omega
      have hP₁P₀ : P₁ ≠ P₀ := fun h => by
        have := congrArg Fin.val h; change p + 1 = p at this; omega
      refine ⟨Equiv.swap k P₀ * Equiv.swap k' P₁,
        Subgroup.mul_mem _ ((swap_mem_blockWeyl_iff L k P₀).mpr hP₀.symm)
          ((swap_mem_blockWeyl_iff L k' P₁).mpr (hk'.trans hP₁.symm)), ?_, ?_⟩
      · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hk'k.symm hkP₁,
          Equiv.swap_apply_left]
      · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left,
          Equiv.swap_apply_of_ne_of_ne hkP₁.symm hP₁P₀]
  have hmem : kpPermutationLift σ u ∈ kpStandardLevi σ L := by
    rw [mem_kpStandardLevi, projection_kpPermutationLift]
    exact permutation_mem_kpLevi_of_mem_blockWeyl L hu
  let g₀ : kpStandardLevi σ L := ⟨_, hmem⟩
  have hg₀ : projection σ (g₀ : σ.Extension) = (permutation r F u⁻¹)⁻¹ := by
    change projection σ (kpPermutationLift σ u) = _
    rw [projection_kpPermutationLift, map_inv, inv_inv]
  obtain ⟨i, hi⟩ := t₂.covers (Induction.quotientMap _ g₀)
  refine ⟨i, ?_⟩
  obtain ⟨q₀, hq₀⟩ := hi
  rintro x ⟨q, rfl⟩
  -- `x = g₀ · (q₀⁻¹ q)`
  have hx : Induction.quotientMap ((kpStandardParabolic σ ∅).subgroupOf (kpStandardLevi σ L))
        ((t₂.representative i)⁻¹ * (q : kpStandardLevi σ L)) =
      Induction.quotientMap ((kpStandardParabolic σ ∅).subgroupOf (kpStandardLevi σ L))
        (g₀ * (((q₀⁻¹ * q : _) : kpStandardLevi σ L))) := by
    have h := QuotientGroup.rightRel_apply.mp (Quotient.exact hq₀)
    apply Quotient.sound
    apply QuotientGroup.rightRel_apply.mpr
    have heq : g₀ * ((q₀⁻¹ * q : _) : kpStandardLevi σ L) *
        ((t₂.representative i)⁻¹ * (q : kpStandardLevi σ L))⁻¹ =
        g₀ * ((t₂.representative i)⁻¹ * (q₀ : kpStandardLevi σ L))⁻¹ := by
      simp only [Subgroup.coe_mul, Subgroup.coe_inv]
      group
    rw [heq]
    exact h
  change Induction.quotientMap _ ((t₂.representative i)⁻¹ * (q : kpStandardLevi σ L)) ∈ _ ∧
    Induction.quotientMap _ ((t₂.representative i)⁻¹ * (q : kpStandardLevi σ L)) ∉ _
  rw [hx]
  have hvk : ((u⁻¹)⁻¹ k).val = p := by rw [inv_inv, huk]
  have hvk' : ((u⁻¹)⁻¹ k').val = p + 1 := by rw [inv_inv, huk']
  exact mem_chainPrefix_of_two_rows σ L t₀ hlast u⁻¹ p hvk hvk' g₀ hg₀ _ (q₀⁻¹ * q).2

end Chain

end Langlands.KazhdanPatterson
