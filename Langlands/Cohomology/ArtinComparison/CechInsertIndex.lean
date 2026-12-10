import Langlands.Cohomology.ArtinComparison.LocalCechExactness

/-! # Inserting an index into a strictly increasing tuple

For a strictly increasing tuple `τ : Fin (q + 1) ↪o ι` and an index `k` not among its entries,
`cechInsert k τ` is the strictly increasing tuple with entries those of `τ` and `k`; the index `k`
sits at position `cechPos k τ`, the number of entries of `τ` below `k`. These are the
combinatorics of the Čech homotopies that remove one member of a cover. -/

namespace Langlands.Cohomology.ArtinComparison

variable {ι : Type*} [LinearOrder ι]

/-- The number of entries of `τ` below `k`. -/
def cechPos (k : ι) {q : ℕ} (τ : Fin (q + 1) ↪o ι) : Fin (q + 2) :=
  ⟨(Finset.univ.filter fun t => τ t < k).card,
    Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans (by simp))⟩

theorem lt_cechPos_iff (k : ι) {q : ℕ} (τ : Fin (q + 1) ↪o ι) (t : Fin (q + 1)) :
    (t : ℕ) < cechPos k τ ↔ τ t < k := by
  constructor
  · intro ht
    by_contra hk
    rw [not_lt] at hk
    have hsub : (Finset.univ.filter fun t' => τ t' < k) ⊆ Finset.Iio t := by
      intro t' ht'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht'
      exact Finset.mem_Iio.2 (τ.lt_iff_lt.1 (ht'.trans_le hk))
    have h := Finset.card_le_card hsub
    rw [Fin.card_Iio] at h
    exact absurd ht (not_lt.2 h)
  · intro hk
    have hsub : Finset.Iic t ⊆ (Finset.univ.filter fun t' => τ t' < k) := by
      intro t' ht'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (τ.le_iff_le.2 (Finset.mem_Iic.1 ht')).trans_lt hk
    have h := Finset.card_le_card hsub
    rw [Fin.card_Iic] at h
    exact h

/-- The position of `k` is characterised by the entries below `k`. -/
theorem cechPos_val_eq (k : ι) {q : ℕ} (τ : Fin (q + 1) ↪o ι) {m : ℕ} (hm : m ≤ q + 1)
    (h : ∀ t : Fin (q + 1), (t : ℕ) < m ↔ τ t < k) : (cechPos k τ : ℕ) = m := by
  have hp := (cechPos k τ).isLt
  rcases lt_trichotomy (cechPos k τ : ℕ) m with hlt | heq | hgt
  · have := (h ⟨(cechPos k τ : ℕ), by omega⟩).1 hlt
    exact absurd ((lt_cechPos_iff k τ _).2 this) (lt_irrefl _)
  · exact heq
  · have := (lt_cechPos_iff k τ ⟨m, by omega⟩).1 hgt
    exact absurd ((h _).2 this) (lt_irrefl _)

theorem strictMono_insertNth_cechPos (k : ι) {q : ℕ} (τ : Fin (q + 1) ↪o ι)
    (hk : k ∉ Set.range τ) :
    StrictMono (Fin.insertNth (α := fun _ => ι) (cechPos k τ) k τ) := by
  have hlt : ∀ t, t.castSucc < cechPos k τ ↔ τ t < k := fun t => by
    rw [Fin.lt_def, Fin.val_castSucc]
    exact lt_cechPos_iff k τ t
  have hne : ∀ t, τ t ≠ k := fun t h => hk ⟨t, h⟩
  intro a b hab
  rcases Fin.eq_self_or_eq_succAbove (cechPos k τ) a with rfl | ⟨s, rfl⟩ <;>
    rcases Fin.eq_self_or_eq_succAbove (cechPos k τ) b with h | ⟨t, rfl⟩
  · exact absurd hab (by rw [h]; exact lt_irrefl _)
  · simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    rw [Fin.lt_succAbove_iff_le_castSucc] at hab
    have h1 : ¬ τ t < k := by rw [← hlt]; exact not_lt.2 hab
    exact lt_of_le_of_ne (not_lt.1 h1) (hne t).symm
  · subst h
    simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    rw [Fin.succAbove_lt_iff_castSucc_lt] at hab
    exact (hlt s).1 hab
  · simp only [Fin.insertNth_apply_succAbove]
    exact τ.lt_iff_lt.2 ((Fin.strictMono_succAbove _).lt_iff_lt.1 hab)

/-- The strictly increasing tuple with entries those of `τ` and `k`. -/
def cechInsert (k : ι) {q : ℕ} (τ : Fin (q + 1) ↪o ι) (hk : k ∉ Set.range τ) :
    Fin (q + 2) ↪o ι :=
  OrderEmbedding.ofStrictMono _ (strictMono_insertNth_cechPos k τ hk)

theorem cechInsert_apply_cechPos (k : ι) {q : ℕ} (τ : Fin (q + 1) ↪o ι) (hk : k ∉ Set.range τ) :
    cechInsert k τ hk (cechPos k τ) = k := by
  simp [cechInsert]

theorem cechInsert_apply_succAbove (k : ι) {q : ℕ} (τ : Fin (q + 1) ↪o ι)
    (hk : k ∉ Set.range τ) (t : Fin (q + 1)) :
    cechInsert k τ hk ((cechPos k τ).succAbove t) = τ t := by
  simp [cechInsert]

theorem cechFace_cechInsert_cechPos (k : ι) {q : ℕ} (τ : Fin (q + 1) ↪o ι)
    (hk : k ∉ Set.range τ) : cechFace (cechInsert k τ hk) (cechPos k τ) = τ := by
  ext t
  rw [cechFace_apply, cechInsert_apply_succAbove]

theorem range_cechFace {q : ℕ} (σ : Fin (q + 2) ↪o ι) (j : Fin (q + 2)) :
    Set.range (cechFace σ j) = Set.range σ \ {σ j} := by
  ext y
  simp only [Set.mem_range, cechFace_apply, Set.mem_sdiff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨⟨_, rfl⟩, fun h => Fin.succAbove_ne j t (σ.injective h)⟩
  · rintro ⟨⟨a, rfl⟩, ha⟩
    rcases Fin.eq_self_or_eq_succAbove j a with rfl | ⟨t, rfl⟩
    · exact absurd rfl ha
    · exact ⟨t, rfl⟩

theorem range_cechInsert (k : ι) {q : ℕ} (τ : Fin (q + 1) ↪o ι) (hk : k ∉ Set.range τ) :
    Set.range (cechInsert k τ hk) = insert k (Set.range τ) := by
  ext y
  simp only [Set.mem_range, Set.mem_insert_iff]
  constructor
  · rintro ⟨a, rfl⟩
    rcases Fin.eq_self_or_eq_succAbove (cechPos k τ) a with rfl | ⟨t, rfl⟩
    · exact Or.inl (cechInsert_apply_cechPos k τ hk)
    · exact Or.inr ⟨t, (cechInsert_apply_succAbove k τ hk t).symm⟩
  · rintro (rfl | ⟨t, rfl⟩)
    · exact ⟨_, cechInsert_apply_cechPos _ τ hk⟩
    · exact ⟨_, cechInsert_apply_succAbove k τ hk t⟩

theorem not_mem_range_cechFace {q : ℕ} (σ : Fin (q + 2) ↪o ι) (p : Fin (q + 2)) :
    σ p ∉ Set.range (cechFace σ p) := by
  rw [range_cechFace]
  exact fun h => h.2 rfl

/-- A tuple containing `k` at position `p` is obtained by inserting `k` into its `p`-th face. -/
theorem eq_cechInsert_cechFace {q : ℕ} (σ : Fin (q + 2) ↪o ι) (p : Fin (q + 2)) :
    σ = cechInsert (σ p) (cechFace σ p) (not_mem_range_cechFace σ p) := by
  rw [← OrderEmbedding.range_inj_of_wellFoundedLT, range_cechInsert, range_cechFace]
  ext y
  simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
  constructor
  · intro hy
    by_cases h : y = σ p
    · exact Or.inl h
    · exact Or.inr ⟨hy, h⟩
  · rintro (rfl | ⟨hy, _⟩)
    · exact ⟨p, rfl⟩
    · exact hy

theorem cechPos_cechFace {q : ℕ} (σ : Fin (q + 2) ↪o ι) (p : Fin (q + 2)) :
    cechPos (σ p) (cechFace σ p) = p := by
  have h := cechInsert_apply_cechPos (σ p) (cechFace σ p) (not_mem_range_cechFace σ p)
  rw [← eq_cechInsert_cechFace] at h
  exact σ.injective h

/-- The faces of an inserted tuple away from the inserted index. -/
theorem cechFace_cechInsert_succAbove (k : ι) {q : ℕ} (σ : Fin (q + 2) ↪o ι)
    (hk : k ∉ Set.range σ) (j : Fin (q + 2)) (hk' : k ∉ Set.range (cechFace σ j)) :
    cechFace (cechInsert k σ hk) ((cechPos k σ).succAbove j) = cechInsert k (cechFace σ j) hk' := by
  rw [← OrderEmbedding.range_inj_of_wellFoundedLT, range_cechFace, range_cechInsert, range_cechInsert,
    range_cechFace, cechInsert_apply_succAbove]
  have hne : k ≠ σ j := fun h => hk ⟨j, h.symm⟩
  ext y
  simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨rfl | hy, hy'⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨hy, hy'⟩
  · rintro (rfl | ⟨hy, hy'⟩)
    · exact ⟨Or.inl rfl, hne⟩
    · exact ⟨Or.inr hy, hy'⟩

/-- The position of `k` in a face of `σ`. -/
theorem cechPos_cechFace_val (k : ι) {q : ℕ} (σ : Fin (q + 2) ↪o ι) (j : Fin (q + 2)) :
    (cechPos k (cechFace σ j) : ℕ) =
      if (j : ℕ) < cechPos k σ then (cechPos k σ : ℕ) - 1 else cechPos k σ := by
  have hp := (cechPos k σ).isLt
  apply cechPos_val_eq
  · split_ifs <;> omega
  · intro t
    rw [cechFace_apply, ← lt_cechPos_iff]
    rcases lt_or_ge t.castSucc j with h | h
    · rw [Fin.succAbove_of_castSucc_lt _ _ h, Fin.val_castSucc]
      rw [Fin.lt_def, Fin.val_castSucc] at h
      split_ifs <;> omega
    · rw [Fin.succAbove_of_le_castSucc _ _ h, Fin.val_succ]
      rw [Fin.le_def, Fin.val_castSucc] at h
      split_ifs <;> omega

/-- The sign relating the faces of an inserted tuple to the insertions into faces. -/
theorem neg_one_pow_cechPos_succAbove (k : ι) {q : ℕ} (σ : Fin (q + 2) ↪o ι) (j : Fin (q + 2)) :
    ((-1 : ℤ) ^ (((cechPos k σ).succAbove j : ℕ) + (cechPos k σ : ℕ))) =
      -((-1) ^ ((j : ℕ) + (cechPos k (cechFace σ j) : ℕ))) := by
  have h : ((cechPos k σ).succAbove j : ℕ) + (cechPos k σ : ℕ) =
      ((j : ℕ) + (cechPos k (cechFace σ j) : ℕ)) + 1 := by
    rw [cechPos_cechFace_val]
    rcases lt_or_ge j.castSucc (cechPos k σ) with h | h
    · rw [Fin.succAbove_of_castSucc_lt _ _ h, Fin.val_castSucc]
      rw [Fin.lt_def, Fin.val_castSucc] at h
      split_ifs <;> omega
    · rw [Fin.succAbove_of_le_castSucc _ _ h, Fin.val_succ]
      rw [Fin.le_def, Fin.val_castSucc] at h
      split_ifs <;> omega
  rw [h, pow_succ]
  ring

end Langlands.Cohomology.ArtinComparison
