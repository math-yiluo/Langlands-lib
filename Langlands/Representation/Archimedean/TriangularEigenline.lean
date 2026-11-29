import Mathlib.Analysis.CStarAlgebra.Matrix

/-! # A common eigenline in a triangular invariant subspace -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Archimedean

variable {ι B : Type*} [Fintype ι]

local notation "E" => EuclideanSpace ℂ ι

private def coordinateOrder (s : ι → ℕ) (i : ι) : ℕ :=
  s i * Fintype.card ι + (Fintype.equivFin ι i).val

private theorem coordinateOrder_lt_of_row_lt (s : ι → ℕ) {i j : ι} (h : s i < s j) :
    coordinateOrder s i < coordinateOrder s j := by
  unfold coordinateOrder
  have hi := (Fintype.equivFin ι i).isLt
  have hj := Nat.mul_le_mul_right (Fintype.card ι) (Nat.succ_le_of_lt h)
  rw [Nat.succ_eq_add_one, Nat.add_mul, Nat.one_mul] at hj
  omega

private theorem coordinateOrder_injective (s : ι → ℕ) : Function.Injective (coordinateOrder s) := by
  intro i j h
  have he : s i = s j := by
    rcases lt_trichotomy (s i) (s j) with hlt | heq | hgt
    · exact ((coordinateOrder_lt_of_row_lt s hlt).ne h).elim
    · exact heq
    · exact ((coordinateOrder_lt_of_row_lt s hgt).ne h.symm).elim
  apply (Fintype.equivFin ι).injective
  apply Fin.ext
  unfold coordinateOrder at h
  rw [he] at h
  exact Nat.add_left_cancel h

/-- With a common strict decrease of row levels at all nonzero off-diagonal
entries, a family has a common eigenline in every nonzero invariant subspace. -/
theorem exists_commonEigenvector_of_rowOrder (s : ι → ℕ) (A : B → Matrix ι ι ℂ)
    (ρ : B → E →L[ℂ] E)
    (htri : ∀ b {i j : ι}, i ≠ j → A b i j ≠ 0 → s i < s j)
    (hcoord : ∀ b (v : E) (i : ι), ρ b v i = ∑ j, A b i j * v j)
    (W : Submodule ℂ E) (hW : W ≠ ⊥) (hstable : ∀ b x, x ∈ W → ρ b x ∈ W) :
    ∃ v ∈ W, v ≠ 0 ∧ ∀ b : B, ∃ c : ℂ, ρ b v = c • v := by
  classical
  let o := coordinateOrder s
  let S (m : ℕ) := ∃ v ∈ W, v ≠ 0 ∧ ∀ i : ι, m < o i → v i = 0
  have hs : ∃ m, S m := by
    obtain ⟨v, hv, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
    exact ⟨Finset.univ.sup o, v, hv, hne, fun i hi =>
      (not_lt_of_ge (Finset.le_sup (f := o) (Finset.mem_univ i)) hi).elim⟩
  let m := Nat.find hs
  obtain ⟨v, hv, hne, hvb⟩ : S m := Nat.find_spec hs
  have hmin (x : E) (hx : x ∈ W) (hxl : ∀ i : ι, m ≤ o i → x i = 0) : x = 0 := by
    by_cases hm : m = 0
    · ext i
      exact hxl i (by omega)
    · by_contra hn
      exact Nat.find_min hs (show m - 1 < m by omega) ⟨x, hx, hn, fun i hi => hxl i (by omega)⟩
  obtain ⟨i, hi⟩ : ∃ i : ι, o i = m := by
    by_contra! h
    apply hne (hmin v hv fun i hi => hvb i (lt_of_le_of_ne hi (Ne.symm (h i))))
  refine ⟨v, hv, hne, fun b => ?_⟩
  have he (k : ι) (hk : m ≤ o k) : ρ b v k = A b k k * v k := by
    rw [hcoord, Finset.sum_eq_single k]
    · intro j _ hj
      by_cases h : o k < o j
      · rw [hvb j (hk.trans_lt h), mul_zero]
      · have hn : A b k j = 0 := by
          by_contra hn
          exact h (coordinateOrder_lt_of_row_lt s (htri b (Ne.symm hj) hn))
        rw [hn, zero_mul]
    · simp
  refine ⟨A b i i, sub_eq_zero.mp (hmin _ (W.sub_mem (hstable b v hv) (W.smul_mem _ hv)) ?_)⟩
  intro k hk
  change ρ b v k - A b i i * v k = 0
  rw [he k hk]
  rcases hk.eq_or_lt with hki | hk
  · have e : k = i := coordinateOrder_injective s (hki.symm.trans hi.symm)
    subst k
    rw [sub_self]
  · rw [hvb k hk, mul_zero, mul_zero, sub_zero]

section CompactOrbit

variable {G H : Type*} [Group G] [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- Under a compact-times-triangular factorization, the compact orbit span of a
triangular eigenvector is group invariant. -/
theorem compact_orbit_span_invariant (ρ : G →* (H →L[ℂ] H)) (K : Subgroup G) (B : Set G)
    (hfactor : ∀ g : G, ∃ (k : K) (b : G), b ∈ B ∧ g = k.val * b)
    (v : H) (heig : ∀ b ∈ B, ∃ c : ℂ, ρ b v = c • v)
    (W : Submodule ℂ H) (hv : v ∈ W) (hW : ∀ g x, x ∈ W → ρ g x ∈ W) :
    let V := Submodule.span ℂ (Set.range fun k : K => ρ k.val v)
    v ∈ V ∧ V ≤ W ∧ ∀ g x, x ∈ V → ρ g x ∈ V := by
  let V := Submodule.span ℂ (Set.range fun k : K => ρ k.val v)
  refine ⟨?_, ?_, fun g => ?_⟩
  · apply Submodule.subset_span
    refine ⟨1, ?_⟩
    change ρ (1 : G) v = v
    simp only [map_one, ContinuousLinearMap.one_apply]
  · apply Submodule.span_le.mpr
    rintro _ ⟨k, rfl⟩
    exact hW k.val v hv
  · have hg : V ≤ V.comap (ρ g).toLinearMap := by
      apply Submodule.span_le.mpr
      rintro _ ⟨k, rfl⟩
      obtain ⟨a, b, hb, h⟩ := hfactor (g * k.val)
      obtain ⟨c, hc⟩ := heig b hb
      have ha : ρ g (ρ k.val v) = c • ρ a.val v := by
        rw [← mul_apply_eq_comp, ← map_mul, h, map_mul, mul_apply_eq_comp, hc, map_smul]
      change ρ g (ρ k.val v) ∈ V
      rw [ha]
      exact V.smul_mem _ (Submodule.subset_span ⟨a, rfl⟩)
    exact fun _ hx => hg hx

end CompactOrbit

end Langlands.Archimedean
