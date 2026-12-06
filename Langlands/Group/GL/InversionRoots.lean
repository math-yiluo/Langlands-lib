import Langlands.Group.GL.UpperBruhatFiltration

/-! # Inversion roots of permutations and length additivity -/

namespace Langlands.GeneralLinear

variable {n : ℕ}

/-- The ordered pairs of distinct indices whose relative order `x` reverses. Each inversion
`(a, b)` with `a < b` appears together with its swap `(b, a)`. -/
def reversedPairs (x : Equiv.Perm (Fin n)) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun ab => ab.1 ≠ ab.2 ∧ (ab.1 < ab.2 ↔ x ab.2 < x ab.1)

theorem mem_reversedPairs {x : Equiv.Perm (Fin n)} {ab : Fin n × Fin n} :
    ab ∈ reversedPairs x ↔ ab.1 ≠ ab.2 ∧ (ab.1 < ab.2 ↔ x ab.2 < x ab.1) := by
  simp [reversedPairs]

theorem mem_reversedPairs_of_lt {x : Equiv.Perm (Fin n)} {a b : Fin n} (h : a < b) :
    (a, b) ∈ reversedPairs x ↔ x b < x a := by
  simp [mem_reversedPairs, h, h.ne]

private theorem reversed_iff_symm {x : Equiv.Perm (Fin n)} {a b : Fin n} (h : a ≠ b) :
    (a < b ↔ x b < x a) ↔ (b < a ↔ x a < x b) := by
  have hx : x a ≠ x b := x.injective.ne h
  rcases lt_or_gt_of_ne h with hab | hab <;> rcases lt_or_gt_of_ne hx with hx' | hx' <;>
    simp [hab, hx', lt_asymm hab, lt_asymm hx']

/-- Reversed pairs are symmetric under exchanging the two entries. -/
theorem swap_mem_reversedPairs {x : Equiv.Perm (Fin n)} {a b : Fin n} :
    (a, b) ∈ reversedPairs x → (b, a) ∈ reversedPairs x := by
  rw [mem_reversedPairs, mem_reversedPairs]
  rintro ⟨hne, h⟩
  exact ⟨hne.symm, (reversed_iff_symm hne).mp h⟩

/-- Each inversion of `x` is counted twice among the reversed pairs. -/
theorem card_reversedPairs (x : Equiv.Perm (Fin n)) :
    (reversedPairs x).card = 2 * permutationInversionCount n x := by
  classical
  rw [permutationInversionCount_eq_card_permutationInversions]
  have hsplit : reversedPairs x = permutationInversions n x ∪
      (permutationInversions n x).map (Equiv.prodComm (Fin n) (Fin n)).toEmbedding := by
    ext ⟨a, b⟩
    simp only [Finset.mem_union, Finset.mem_map_equiv, mem_permutationInversions_iff,
      mem_reversedPairs, Equiv.prodComm_symm, Equiv.prodComm_apply, Prod.swap_prod_mk]
    constructor
    · rintro ⟨hne, hiff⟩
      rcases lt_or_gt_of_ne hne with h | h
      · exact Or.inl ⟨h, hiff.mp h⟩
      · exact Or.inr ⟨h, ((reversed_iff_symm hne).mp hiff).mp h⟩
    · rintro (⟨h, hx⟩ | ⟨h, hx⟩)
      · exact ⟨h.ne, iff_of_true h hx⟩
      · exact ⟨h.ne', (reversed_iff_symm h.ne').mpr (iff_of_true h hx)⟩
  rw [hsplit, Finset.card_union_of_disjoint, Finset.card_map, two_mul]
  rw [Finset.disjoint_left]
  rintro ⟨a, b⟩ h1 h2
  simp only [Finset.mem_map_equiv, mem_permutationInversions_iff, Equiv.prodComm_symm,
    Equiv.prodComm_apply, Prod.swap_prod_mk] at h1 h2
  exact lt_asymm h1.1 h2.1

/-- The pairs carried by `y` into reversed pairs of `x`. -/
def transportedReversedPairs (x y : Equiv.Perm (Fin n)) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun ab => (y ab.1, y ab.2) ∈ reversedPairs x

theorem card_transportedReversedPairs (x y : Equiv.Perm (Fin n)) :
    (transportedReversedPairs x y).card = (reversedPairs x).card :=
  Finset.card_equiv (Equiv.prodCongr y y) fun ab => by
    simp only [transportedReversedPairs, Finset.mem_filter, Finset.mem_univ, true_and]
    rfl

/-- A pair is reversed by `x * y` exactly when it is reversed by one but not both of `y` and
the transport of `x` along `y`. -/
theorem mem_reversedPairs_mul {x y : Equiv.Perm (Fin n)} {a b : Fin n} :
    (a, b) ∈ reversedPairs (x * y) ↔
      ¬((a, b) ∈ reversedPairs y ↔ (y a, y b) ∈ reversedPairs x) := by
  simp only [mem_reversedPairs, Equiv.Perm.mul_apply]
  by_cases hab : a = b
  · subst hab
    simp
  · have hy : y a ≠ y b := y.injective.ne hab
    simp only [ne_eq, hab, hy, not_false_eq_true, true_and]
    have hlt : y b < y a ↔ ¬ y a < y b :=
      ⟨fun h => lt_asymm h, fun h => lt_of_le_of_ne (not_lt.mp h) hy.symm⟩
    rw [hlt]
    tauto

/-- The counting identity `|R(xy)| + 2 |R(y) ∩ y^*R(x)| = |R(y)| + |R(x)|`, where `y^*R(x)` is
`transportedReversedPairs x y`, the inverse image of `R(x)` under `(a, b) ↦ (y a, y b)`. -/
theorem card_reversedPairs_mul_add (x y : Equiv.Perm (Fin n)) :
    (reversedPairs (x * y)).card + 2 * (reversedPairs y ∩ transportedReversedPairs x y).card =
      (reversedPairs y).card + (reversedPairs x).card := by
  classical
  have heq : reversedPairs (x * y) =
      (reversedPairs y ∪ transportedReversedPairs x y) \
        (reversedPairs y ∩ transportedReversedPairs x y) := by
    ext ⟨c, d⟩
    rw [mem_reversedPairs_mul]
    simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter, transportedReversedPairs,
      Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  have h1 := Finset.card_union_add_card_inter (reversedPairs y) (transportedReversedPairs x y)
  have h2 := Finset.card_sdiff_add_card_eq_card
    ((Finset.inter_subset_left).trans Finset.subset_union_left :
      reversedPairs y ∩ transportedReversedPairs x y ⊆
        reversedPairs y ∪ transportedReversedPairs x y)
  rw [heq, ← card_transportedReversedPairs x y]
  omega

/-- The inversion count of the inverse permutation. -/
theorem permutationInversionCount_inv (w : Equiv.Perm (Fin n)) :
    permutationInversionCount n w⁻¹ = permutationInversionCount n w := by
  have h : (reversedPairs w).card = (reversedPairs w⁻¹).card := by
    apply Finset.card_equiv (Equiv.prodCongr w w)
    rintro ⟨a, b⟩
    simp only [mem_reversedPairs, Equiv.prodCongr_apply, Prod.map, ne_eq,
      EmbeddingLike.apply_eq_iff_eq, Equiv.Perm.coe_inv, Equiv.symm_apply_apply]
    constructor
    · rintro ⟨hne, hiff⟩
      exact ⟨hne, ((reversed_iff_symm hne).mp hiff).symm⟩
    · rintro ⟨hne, hiff⟩
      exact ⟨hne, (reversed_iff_symm hne).mpr hiff.symm⟩
  rw [card_reversedPairs, card_reversedPairs] at h
  omega

/-- Under length additivity, a pair reversed by `y` is carried by `y` to a pair not reversed
by `x`. -/
theorem not_mem_reversedPairs_of_add {x y : Equiv.Perm (Fin n)}
    (h : permutationInversionCount n (x * y) =
      permutationInversionCount n x + permutationInversionCount n y)
    {a b : Fin n} (hy : (a, b) ∈ reversedPairs y) : (y a, y b) ∉ reversedPairs x := by
  classical
  intro hx
  have hc := card_reversedPairs_mul_add x y
  have hpos : 0 < (reversedPairs y ∩ transportedReversedPairs x y).card :=
    Finset.card_pos.mpr ⟨(a, b), Finset.mem_inter.mpr ⟨hy, by
      simpa [transportedReversedPairs] using hx⟩⟩
  rw [card_reversedPairs, card_reversedPairs, card_reversedPairs, h] at hc
  omega

/-! ### Roots of the standard intertwining integral -/

/-- `(i, j)` indexes a root of `U ∩ w U⁻ w⁻¹`: `i < j` and `w⁻¹ j < w⁻¹ i`. These are the
positive roots made negative by `w⁻¹`, with the convention that the permutation matrix of `w`
sends `e j` to `e (w j)`. -/
def IsInversionRoot (w : Equiv.Perm (Fin n)) (ij : Fin n × Fin n) : Prop :=
  ij.1 < ij.2 ∧ w⁻¹ ij.2 < w⁻¹ ij.1

instance (w : Equiv.Perm (Fin n)) : DecidablePred (IsInversionRoot w) :=
  fun _ => inferInstanceAs (Decidable (_ ∧ _))

theorem isInversionRoot_iff_mem_reversedPairs (w : Equiv.Perm (Fin n)) (i j : Fin n) :
    IsInversionRoot w (i, j) ↔ i < j ∧ (i, j) ∈ reversedPairs w⁻¹ := by
  constructor
  · rintro ⟨h, hw⟩
    exact ⟨h, (mem_reversedPairs_of_lt h).mpr hw⟩
  · rintro ⟨h, hw⟩
    exact ⟨h, (mem_reversedPairs_of_lt h).mp hw⟩

/-- The number of roots of `U ∩ w U⁻ w⁻¹` is the inversion count of `w`. -/
theorem card_isInversionRoot (w : Equiv.Perm (Fin n)) :
    Fintype.card {ij // IsInversionRoot w ij} = permutationInversionCount n w := by
  rw [← permutationInversionCount_inv, permutationInversionCount_eq_fintypeCard]
  exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ => Iff.rfl)

variable {w₁ w₂ : Equiv.Perm (Fin n)}

private theorem add_inv (h : permutationInversionCount n (w₁ * w₂) =
      permutationInversionCount n w₁ + permutationInversionCount n w₂) :
    permutationInversionCount n (w₂⁻¹ * w₁⁻¹) =
      permutationInversionCount n w₂⁻¹ + permutationInversionCount n w₁⁻¹ := by
  rw [← mul_inv_rev, permutationInversionCount_inv, permutationInversionCount_inv,
    permutationInversionCount_inv, h, add_comm]

/-- For a length-additive product `w₁ w₂`, the permutation `w₁` keeps the order of the two
entries of every root of `U ∩ w₂ U⁻ w₂⁻¹`. -/
theorem lt_of_isInversionRoot_of_add
    (h : permutationInversionCount n (w₁ * w₂) =
      permutationInversionCount n w₁ + permutationInversionCount n w₂)
    {k l : Fin n} (hkl : IsInversionRoot w₂ (k, l)) : w₁ k < w₁ l := by
  have hk : (k, l) ∈ reversedPairs w₂⁻¹ := ((isInversionRoot_iff_mem_reversedPairs _ _ _).mp hkl).2
  rcases lt_trichotomy (w₁ k) (w₁ l) with hlt | heq | hgt
  · exact hlt
  · exact absurd (w₁.injective heq) hkl.1.ne
  · exfalso
    have hrev : (w₁ l, w₁ k) ∈ reversedPairs w₁⁻¹ := by
      rw [mem_reversedPairs_of_lt hgt]
      simpa using hkl.1
    have hn := not_mem_reversedPairs_of_add (add_inv h) hrev
    apply hn
    simpa using swap_mem_reversedPairs hk

/-- For a length-additive product, the roots of `U ∩ w₁w₂ U⁻ (w₁w₂)⁻¹` are those of
`U ∩ w₁ U⁻ w₁⁻¹` together with the `w₁`-translates of those of `U ∩ w₂ U⁻ w₂⁻¹`. -/
theorem isInversionRoot_mul_iff
    (h : permutationInversionCount n (w₁ * w₂) =
      permutationInversionCount n w₁ + permutationInversionCount n w₂) (i j : Fin n) :
    IsInversionRoot (w₁ * w₂) (i, j) ↔
      IsInversionRoot w₁ (i, j) ∨ IsInversionRoot w₂ (w₁⁻¹ i, w₁⁻¹ j) := by
  have hadd := add_inv h
  constructor
  · rintro ⟨hij, hw⟩
    have hrev : (i, j) ∈ reversedPairs (w₂⁻¹ * w₁⁻¹) := by
      rw [mem_reversedPairs_of_lt hij]
      simpa [mul_inv_rev] using hw
    rw [mem_reversedPairs_mul] at hrev
    by_cases h₁ : (i, j) ∈ reversedPairs w₁⁻¹
    · exact Or.inl ⟨hij, (mem_reversedPairs_of_lt hij).mp h₁⟩
    · have h₂ : (w₁⁻¹ i, w₁⁻¹ j) ∈ reversedPairs w₂⁻¹ := by tauto
      right
      have hlt : w₁⁻¹ i < w₁⁻¹ j := by
        rw [mem_reversedPairs_of_lt hij] at h₁
        rcases lt_trichotomy (w₁⁻¹ i) (w₁⁻¹ j) with hl | he | hg
        · exact hl
        · exact absurd ((w₁⁻¹).injective he) hij.ne
        · exact absurd hg h₁
      exact ⟨hlt, (mem_reversedPairs_of_lt hlt).mp h₂⟩
  · rintro (⟨hij, hw⟩ | hroot)
    · have h₁ : (i, j) ∈ reversedPairs w₁⁻¹ := (mem_reversedPairs_of_lt hij).mpr hw
      have h₂ := not_mem_reversedPairs_of_add hadd h₁
      have hrev : (i, j) ∈ reversedPairs (w₂⁻¹ * w₁⁻¹) := by
        rw [mem_reversedPairs_mul]
        tauto
      refine ⟨hij, ?_⟩
      rw [mem_reversedPairs_of_lt hij] at hrev
      simpa [mul_inv_rev] using hrev
    · have hij : i < j := by
        simpa using lt_of_isInversionRoot_of_add h hroot
      have h₁ : (i, j) ∉ reversedPairs w₁⁻¹ := by
        rw [mem_reversedPairs_of_lt hij]
        exact lt_asymm hroot.1
      have h₂ : (w₁⁻¹ i, w₁⁻¹ j) ∈ reversedPairs w₂⁻¹ :=
        (mem_reversedPairs_of_lt hroot.1).mpr hroot.2
      have hrev : (i, j) ∈ reversedPairs (w₂⁻¹ * w₁⁻¹) := by
        rw [mem_reversedPairs_mul]
        tauto
      refine ⟨hij, ?_⟩
      rw [mem_reversedPairs_of_lt hij] at hrev
      simpa [mul_inv_rev] using hrev

/-! ### Simple reflections -/

/-- The transposition exchanging `k` and `k'`. It is the simple reflection at `k` when `k'` is
the successor of `k`. -/
def simpleReflection (k k' : Fin n) : Equiv.Perm (Fin n) := Equiv.swap k k'

/-- The reversed pairs of a simple reflection. -/
theorem mem_reversedPairs_simpleReflection {k k' : Fin n} (hk : k.val + 1 = k'.val)
    {a b : Fin n} :
    (a, b) ∈ reversedPairs (simpleReflection k k') ↔ (a = k ∧ b = k') ∨ (a = k' ∧ b = k) := by
  rw [mem_reversedPairs]
  simp only [simpleReflection, Equiv.swap_apply_def]
  split_ifs with h1 h2 h3 h4 h5 h6 <;> simp only [Fin.lt_def, Fin.ext_iff, ne_eq] at * <;> omega

/-- A simple reflection has a single inversion. -/
theorem permutationInversionCount_simpleReflection {k k' : Fin n} (hk : k.val + 1 = k'.val) :
    permutationInversionCount n (simpleReflection k k') = 1 := by
  have h := card_reversedPairs (simpleReflection k k')
  have hk' : k ≠ k' := fun h => by rw [Fin.ext_iff] at h; omega
  have hset : reversedPairs (simpleReflection k k') = {(k, k'), (k', k)} := by
    ext ⟨a, b⟩
    rw [mem_reversedPairs_simpleReflection hk]
    simp
  rw [hset, Finset.card_pair (by simp [hk'])] at h
  omega

/-- A right descent `w (k + 1) < w k` lowers the inversion count by one. -/
theorem permutationInversionCount_mul_simpleReflection {w : Equiv.Perm (Fin n)} {k k' : Fin n}
    (hk : k.val + 1 = k'.val) (hw : w k' < w k) :
    permutationInversionCount n (w * simpleReflection k k') + 1 =
      permutationInversionCount n w := by
  classical
  have hc := card_reversedPairs_mul_add (w * simpleReflection k k') (simpleReflection k k')
  have hss : w * simpleReflection k k' * simpleReflection k k' = w := by
    simp [simpleReflection, mul_assoc]
  have hkk : k < k' := by rw [Fin.lt_def]; omega
  have hempty : (reversedPairs (simpleReflection k k') ∩
      transportedReversedPairs (w * simpleReflection k k') (simpleReflection k k')).card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    rintro ⟨a, b⟩ hab
    rw [Finset.mem_inter, mem_reversedPairs_simpleReflection hk] at hab
    obtain ⟨hab, h₂⟩ := hab
    simp only [transportedReversedPairs, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_reversedPairs, Equiv.Perm.mul_apply, simpleReflection, Equiv.swap_apply_self] at h₂
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [Equiv.swap_apply_left, Equiv.swap_apply_right] at h₂
      exact lt_asymm hkk (h₂.2.mpr hw)
    · simp only [Equiv.swap_apply_left, Equiv.swap_apply_right] at h₂
      exact lt_asymm hw (h₂.2.mp hkk)
  rw [hss, hempty, card_reversedPairs, card_reversedPairs, card_reversedPairs,
    permutationInversionCount_simpleReflection hk] at hc
  omega

/-- The unique inversion of an adjacent transposition is the exchanged pair. -/
theorem permutationInversions_adjacentSwap {m : ℕ} {i j : Fin m}
    (hij : i.val + 1 = j.val) :
    permutationInversions m (Equiv.swap i j) = {(i, j)} := by
  have hcard : (permutationInversions m (Equiv.swap i j)).card = 1 := by
    rw [← permutationInversionCount_eq_card_permutationInversions]
    exact permutationInversionCount_simpleReflection hij
  have hlt : i < j := by
    rw [Fin.lt_def]
    omega
  have hmem : (i, j) ∈ permutationInversions m (Equiv.swap i j) := by
    rw [mem_permutationInversions_iff]
    simpa only [Equiv.swap_apply_left, Equiv.swap_apply_right] using And.intro hlt hlt
  obtain ⟨pair, hp⟩ := Finset.card_eq_one.mp hcard
  rw [hp, Finset.mem_singleton] at hmem
  rw [hp, hmem]

end Langlands.GeneralLinear
