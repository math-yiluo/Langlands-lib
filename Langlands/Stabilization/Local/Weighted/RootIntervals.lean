import Langlands.Stabilization.Local.Weighted.RootIntervalsStatement
import Langlands.LinearAlgebra.GMFamilyRootGeometry

/-! # Integer intervals on restricted root rays

This file proves `RootIntervals`, the Euclidean form of Mœglin–Waldspurger, *Stabilisation de
la formule des traces tordue*, vol. 1, II.1.8(4).

The first part concerns an arbitrary finite set `T` of nonzero vectors in a real inner product
space that is closed under subtraction of members with positive inner product. On each open
ray, the members of `T` are `β, 2β, …, Nβ` for the shortest member `β` on that ray, and these
shortest members are the indivisible ones. The second part shows that the nonzero projections
of a root set to a Levi flat form such a set: the sum of the roots in a fibre of the projection
is fixed by the reflections in the roots vanishing on the flat, hence equals the cardinality
of the fibre times the projected root. -/

noncomputable section

open Classical Langlands.GMFamily
open scoped RealInnerProductSpace

namespace Langlands.Stabilization.Local.Weighted

/-! ## Finite sets closed under subtraction -/

section Rays

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- If `β ∈ T` has no shorter positive multiple in `T`, then every positive multiple of `β`
in `T` is a positive integer multiple. -/
theorem exists_nat_eq_of_smul_mem {T : Finset V} (h0 : (0 : V) ∉ T)
    (hsub : ∀ α ∈ T, ∀ β ∈ T, α ≠ β → 0 < ⟪α, β⟫ → α - β ∈ T)
    {β : V} (hβ : β ∈ T) (hmin : ∀ s : ℝ, 0 < s → s < 1 → s • β ∉ T)
    {t : ℝ} (ht : 0 < t) (htβ : t • β ∈ T) : ∃ n : ℕ, 0 < n ∧ t = n := by
  have hβ0 : β ≠ 0 := fun h => h0 (h ▸ hβ)
  have hβpos : 0 < ⟪β, β⟫ := real_inner_self_pos.mpr hβ0
  have key : ∀ k : ℕ, ∀ t : ℝ, 0 < t → t ≤ k → t • β ∈ T → ∃ n : ℕ, 0 < n ∧ t = n := by
    intro k
    induction k with
    | zero =>
      intro t ht htk _
      exfalso
      rw [Nat.cast_zero] at htk
      linarith
    | succ k ih =>
      intro t ht htk htβ
      rcases lt_trichotomy t 1 with h1 | h1 | h1
      · exact absurd htβ (hmin t ht h1)
      · exact ⟨1, one_pos, by rw [h1, Nat.cast_one]⟩
      · have hne : t • β ≠ β := by
          intro h
          have h' : t • β = (1 : ℝ) • β := by rw [one_smul]; exact h
          exact h1.ne' (smul_left_injective ℝ hβ0 h')
        have hinner : 0 < ⟪t • β, β⟫ := by
          rw [real_inner_smul_left]; exact mul_pos ht hβpos
        have hmem := hsub _ htβ _ hβ hne hinner
        rw [show t • β - β = (t - 1) • β by rw [sub_smul, one_smul]] at hmem
        obtain ⟨n, -, hn⟩ := ih (t - 1) (by linarith) (by push_cast at htk; linarith) hmem
        exact ⟨n + 1, n.succ_pos, by push_cast; linarith⟩
  obtain ⟨k, hk⟩ := exists_nat_ge t
  exact key k t ht hk htβ

/-- If `β` and `Nβ` lie in `T`, then so does `nβ` for every `1 ≤ n ≤ N`. -/
theorem natCast_smul_mem_of_le {T : Finset V} (h0 : (0 : V) ∉ T)
    (hsub : ∀ α ∈ T, ∀ β ∈ T, α ≠ β → 0 < ⟪α, β⟫ → α - β ∈ T)
    {β : V} (hβ : β ∈ T) {N : ℕ} (hN : (N : ℝ) • β ∈ T) {n : ℕ} (hn : 0 < n)
    (hnN : n ≤ N) : (n : ℝ) • β ∈ T := by
  have hβ0 : β ≠ 0 := fun h => h0 (h ▸ hβ)
  have hβpos : 0 < ⟪β, β⟫ := real_inner_self_pos.mpr hβ0
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hnN
  clear hnN
  induction j with
  | zero => simpa using hN
  | succ j ih =>
    apply ih
    have hcast : ((n + (j + 1) : ℕ) : ℝ) = ((n + j : ℕ) : ℝ) + 1 := by push_cast; ring
    have hne : ((n + (j + 1) : ℕ) : ℝ) • β ≠ β := by
      intro h
      have h' : ((n + (j + 1) : ℕ) : ℝ) • β = (1 : ℝ) • β := by rw [one_smul]; exact h
      have h'' : ((n + (j + 1) : ℕ) : ℝ) = 1 := smul_left_injective ℝ hβ0 h'
      have h''' : n + (j + 1) = 1 := by exact_mod_cast h''
      omega
    have hinner : 0 < ⟪((n + (j + 1) : ℕ) : ℝ) • β, β⟫ := by
      rw [real_inner_smul_left]; exact mul_pos (by positivity) hβpos
    have hmem := hsub _ hN _ hβ hne hinner
    rw [hcast, add_smul, one_smul, add_sub_cancel_right] at hmem
    exact hmem

/-- Every member of `T` is a positive integer multiple of a member of `T` that has no shorter
positive multiple in `T`. -/
theorem exists_minimal_of_mem {T : Finset V} (h0 : (0 : V) ∉ T)
    (hsub : ∀ α ∈ T, ∀ β ∈ T, α ≠ β → 0 < ⟪α, β⟫ → α - β ∈ T) {γ : V} (hγ : γ ∈ T) :
    ∃ β ∈ T, (∀ s : ℝ, 0 < s → s < 1 → s • β ∉ T) ∧ ∃ n : ℕ, 0 < n ∧ γ = (n : ℝ) • β := by
  let S := T.filter fun δ => ∃ t : ℝ, 0 < t ∧ δ = t • γ
  have hS : S.Nonempty := ⟨γ, Finset.mem_filter.mpr ⟨hγ, 1, one_pos, (one_smul ℝ γ).symm⟩⟩
  obtain ⟨β, hβS, hle⟩ := S.exists_min_image (fun δ => ‖δ‖) hS
  obtain ⟨hβ, t, ht, hβt⟩ := Finset.mem_filter.mp hβS
  have hβ0 : β ≠ 0 := fun h => h0 (h ▸ hβ)
  have hmin : ∀ s : ℝ, 0 < s → s < 1 → s • β ∉ T := by
    intro s hs hs1 hsT
    have hmem : s • β ∈ S :=
      Finset.mem_filter.mpr ⟨hsT, s * t, mul_pos hs ht, by rw [hβt, smul_smul]⟩
    have h := hle _ hmem
    simp only [norm_smul, Real.norm_of_nonneg hs.le] at h
    have hpos : 0 < ‖β‖ := norm_pos_iff.mpr hβ0
    nlinarith
  refine ⟨β, hβ, hmin, ?_⟩
  have hγβ : t⁻¹ • β = γ := by rw [hβt, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
  obtain ⟨n, hn, htn⟩ :=
    exists_nat_eq_of_smul_mem h0 hsub hβ hmin (inv_pos.mpr ht) (by rw [hγβ]; exact hγ)
  exact ⟨n, hn, by rw [← hγβ, htn]⟩

/-- Two members of `T` without shorter positive multiples in `T` that lie on the same open ray
are equal. -/
theorem eq_of_minimal_of_eq_smul {T : Finset V} {β₁ β₂ : V} (h₁ : β₁ ∈ T) (h₂ : β₂ ∈ T)
    (hmin₁ : ∀ s : ℝ, 0 < s → s < 1 → s • β₁ ∉ T)
    (hmin₂ : ∀ s : ℝ, 0 < s → s < 1 → s • β₂ ∉ T)
    {c : ℝ} (hc : 0 < c) (h : β₁ = c • β₂) : β₁ = β₂ := by
  rcases lt_trichotomy c 1 with hc1 | rfl | hc1
  · exact (hmin₂ c hc hc1 (by rw [← h]; exact h₁)).elim
  · rw [h, one_smul]
  · have h' : c⁻¹ • β₁ = β₂ := by rw [h, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
    exact (hmin₁ c⁻¹ (inv_pos.mpr hc) (inv_lt_one_of_one_lt₀ hc1)
      (by rw [h']; exact h₂)).elim

/-- For a finite set closed under subtraction, the indivisible members are the members without
shorter positive multiples in the set. -/
theorem mem_indivisibleRoots_iff {T : Finset V} (h0 : (0 : V) ∉ T)
    (hsub : ∀ α ∈ T, ∀ β ∈ T, α ≠ β → 0 < ⟪α, β⟫ → α - β ∈ T) {β : V} :
    β ∈ indivisibleRoots T ↔ β ∈ T ∧ ∀ s : ℝ, 0 < s → s < 1 → s • β ∉ T := by
  unfold indivisibleRoots
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨hβ, hnot⟩
    refine ⟨hβ, ?_⟩
    obtain ⟨β', hβ', hmin', n, hn, hβn⟩ := exists_minimal_of_mem h0 hsub hβ
    rcases Nat.lt_or_ge 1 n with h1 | h1
    · exact (hnot ⟨β', hβ', Finset.mem_filter.mpr
        ⟨hβ, n, h1, by rw [hβn, Nat.cast_smul_eq_nsmul]⟩⟩).elim
    · have hn1 : n = 1 := by omega
      rw [hn1, Nat.cast_one, one_smul] at hβn
      rw [hβn]
      exact hmin'
  · rintro ⟨hβ, hmin⟩
    refine ⟨hβ, ?_⟩
    rintro ⟨β', hβ', hmem⟩
    obtain ⟨-, n, hn, hβn⟩ := Finset.mem_filter.mp hmem
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (zero_lt_one.trans hn)
    apply hmin (n : ℝ)⁻¹ (inv_pos.mpr hn0) (inv_lt_one_of_one_lt₀ (by exact_mod_cast hn))
    rw [hβn, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hn0.ne', one_smul]
    exact hβ'

/-- A finite set of nonzero vectors closed under subtraction is partitioned by the positive
integer multiples of its indivisible members. -/
theorem indivisibleSystem_of_sub_mem {T : Finset V} (h0 : (0 : V) ∉ T)
    (hsub : ∀ α ∈ T, ∀ β ∈ T, α ≠ β → 0 < ⟪α, β⟫ → α - β ∈ T) :
    IndivisibleSystem T (indivisibleRoots T) := by
  refine ⟨h0, Finset.filter_subset _ _, fun γ hγ => ?_⟩
  obtain ⟨β, hβ, hmin, n, hn, hγn⟩ := exists_minimal_of_mem h0 hsub hγ
  refine ⟨β, ⟨(mem_indivisibleRoots_iff h0 hsub).mpr ⟨hβ, hmin⟩,
    Finset.mem_filter.mpr ⟨hγ, n, hn, by rw [hγn, Nat.cast_smul_eq_nsmul]⟩⟩, ?_⟩
  rintro β' ⟨hβ'I, hγβ'⟩
  obtain ⟨hβ', hmin'⟩ := (mem_indivisibleRoots_iff h0 hsub).mp hβ'I
  obtain ⟨-, m, hm, hγm⟩ := Finset.mem_filter.mp hγβ'
  rw [← Nat.cast_smul_eq_nsmul ℝ] at hγm
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  apply eq_of_minimal_of_eq_smul hβ' hβ hmin' hmin (div_pos hn0 hm0)
  calc β' = (m : ℝ)⁻¹ • ((m : ℝ) • β') := by rw [smul_smul, inv_mul_cancel₀ hm0.ne', one_smul]
    _ = (m : ℝ)⁻¹ • ((n : ℝ) • β) := by rw [← hγm, hγn]
    _ = ((n : ℝ) / m) • β := by rw [smul_smul, div_eq_inv_mul]

/-- For a finite set of nonzero vectors closed under subtraction, the members on the ray of an
indivisible member `β` are exactly `β, 2β, …, Nβ` for a unique `N > 0`. -/
theorem existsUnique_interval_of_sub_mem {T : Finset V} (h0 : (0 : V) ∉ T)
    (hsub : ∀ α ∈ T, ∀ β ∈ T, α ≠ β → 0 < ⟪α, β⟫ → α - β ∈ T)
    {β : V} (hβI : β ∈ indivisibleRoots T) :
    ∃! N : ℕ, 0 < N ∧ ∀ γ : V,
      (γ ∈ T ∧ ∃ t : ℝ, 0 < t ∧ γ = t • β) ↔ (∃ n : ℕ, 0 < n ∧ n ≤ N ∧ γ = n • β) := by
  obtain ⟨hβ, hmin⟩ := (mem_indivisibleRoots_iff h0 hsub).mp hβI
  have hβ0 : β ≠ 0 := fun h => h0 (h ▸ hβ)
  have hβpos : 0 < ⟪β, β⟫ := real_inner_self_pos.mpr hβ0
  let S := T.filter fun γ => ∃ t : ℝ, 0 < t ∧ γ = t • β
  have hS : S.Nonempty := ⟨β, Finset.mem_filter.mpr ⟨hβ, 1, one_pos, (one_smul ℝ β).symm⟩⟩
  obtain ⟨γ₀, hγ₀S, hle⟩ := S.exists_max_image (fun γ => ⟪γ, β⟫) hS
  obtain ⟨hγ₀, t₀, ht₀, hγ₀t⟩ := Finset.mem_filter.mp hγ₀S
  obtain ⟨N, hN, hNt⟩ :=
    exists_nat_eq_of_smul_mem h0 hsub hβ hmin ht₀ (by rw [← hγ₀t]; exact hγ₀)
  have hNβ : (N : ℝ) • β ∈ T := by rw [← hNt, ← hγ₀t]; exact hγ₀
  have hP : ∀ γ : V, (γ ∈ T ∧ ∃ t : ℝ, 0 < t ∧ γ = t • β) ↔
      (∃ n : ℕ, 0 < n ∧ n ≤ N ∧ γ = n • β) := by
    intro γ
    constructor
    · rintro ⟨hγ, t, ht, rfl⟩
      obtain ⟨n, hn, rfl⟩ := exists_nat_eq_of_smul_mem h0 hsub hβ hmin ht hγ
      refine ⟨n, hn, ?_, Nat.cast_smul_eq_nsmul ℝ n β⟩
      have h := hle _ (Finset.mem_filter.mpr ⟨hγ, n, ht, rfl⟩)
      simp only [hγ₀t, hNt, real_inner_smul_left] at h
      have h' : (n : ℝ) ≤ N := le_of_mul_le_mul_right h hβpos
      exact_mod_cast h'
    · rintro ⟨n, hn, hnN, rfl⟩
      refine ⟨?_, n, by exact_mod_cast hn, (Nat.cast_smul_eq_nsmul ℝ n β).symm⟩
      rw [← Nat.cast_smul_eq_nsmul ℝ]
      exact natCast_smul_mem_of_le h0 hsub hβ hNβ hn hnN
  have key : ∀ M M' : ℕ, 0 < M →
      (∀ γ : V, (γ ∈ T ∧ ∃ t : ℝ, 0 < t ∧ γ = t • β) ↔ (∃ n : ℕ, 0 < n ∧ n ≤ M ∧ γ = n • β)) →
      (∀ γ : V, (γ ∈ T ∧ ∃ t : ℝ, 0 < t ∧ γ = t • β) ↔ (∃ n : ℕ, 0 < n ∧ n ≤ M' ∧ γ = n • β)) →
      M ≤ M' := by
    intro M M' hM hPM hPM'
    obtain ⟨hmem, -⟩ := (hPM (M • β)).mpr ⟨M, hM, le_rfl, rfl⟩
    obtain ⟨n, -, hnM', hneq⟩ := (hPM' (M • β)).mp
      ⟨hmem, M, by exact_mod_cast hM, (Nat.cast_smul_eq_nsmul ℝ M β).symm⟩
    rw [← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ] at hneq
    have hMn : (M : ℝ) = n := smul_left_injective ℝ hβ0 hneq
    have hMn' : M = n := by exact_mod_cast hMn
    omega
  refine ⟨N, ⟨hN, hP⟩, ?_⟩
  rintro N' ⟨hN', hP'⟩
  exact le_antisymm (key N' N hN' hP' hP) (key N N' hN hP hP')

/-- If, in addition, the set is stable under negation, nonempty and contained in a line, then
it consists of `±β, ±2β, …, ±Nβ` for an indivisible `β`, whose negative is the only other
indivisible member. -/
theorem rankOne_of_sub_mem {T : Finset V} (h0 : (0 : V) ∉ T)
    (hsub : ∀ α ∈ T, ∀ β ∈ T, α ≠ β → 0 < ⟪α, β⟫ → α - β ∈ T)
    (hneg : ∀ γ ∈ T, -γ ∈ T) (hline : ∀ α ∈ T, ∀ β ∈ T, ∃ c : ℝ, α = c • β)
    (hne : T.Nonempty) :
    ∃ β ∈ indivisibleRoots T, (∀ α, α ∈ indivisibleRoots T ↔ α = β ∨ α = -β) ∧
      ∃! N : ℕ, 0 < N ∧ ∀ γ : V,
        γ ∈ T ↔ ∃ n : ℕ, 0 < n ∧ n ≤ N ∧ (γ = n • β ∨ γ = -(n • β)) := by
  obtain ⟨γ₀, hγ₀⟩ := hne
  obtain ⟨β, hβ, hmin, -⟩ := exists_minimal_of_mem h0 hsub hγ₀
  have hβ0 : β ≠ 0 := fun h => h0 (h ▸ hβ)
  have hβI : β ∈ indivisibleRoots T := (mem_indivisibleRoots_iff h0 hsub).mpr ⟨hβ, hmin⟩
  have hnegmin : ∀ s : ℝ, 0 < s → s < 1 → s • (-β) ∉ T := by
    intro s hs hs1 h
    apply hmin s hs hs1
    have h' := hneg _ h
    rwa [smul_neg, neg_neg] at h'
  have hnegI : -β ∈ indivisibleRoots T :=
    (mem_indivisibleRoots_iff h0 hsub).mpr ⟨hneg β hβ, hnegmin⟩
  have hsign : ∀ γ ∈ T, (∃ t : ℝ, 0 < t ∧ γ = t • β) ∨ (∃ t : ℝ, 0 < t ∧ -γ = t • β) := by
    intro γ hγ
    obtain ⟨c, hc⟩ := hline γ hγ β hβ
    rcases lt_trichotomy c 0 with hc0 | hc0 | hc0
    · exact Or.inr ⟨-c, neg_pos.mpr hc0, by rw [hc, neg_smul]⟩
    · exfalso
      rw [hc0, zero_smul] at hc
      exact h0 (hc ▸ hγ)
    · exact Or.inl ⟨c, hc0, hc⟩
  obtain ⟨N, ⟨hN, hP⟩, huniq⟩ := existsUnique_interval_of_sub_mem h0 hsub hβI
  refine ⟨β, hβI, fun α => ⟨fun hα => ?_, ?_⟩, ?_⟩
  · obtain ⟨hαT, hαmin⟩ := (mem_indivisibleRoots_iff h0 hsub).mp hα
    rcases hsign α hαT with ⟨t, ht, hαt⟩ | ⟨t, ht, hαt⟩
    · exact Or.inl (eq_of_minimal_of_eq_smul hαT hβ hαmin hmin ht hαt)
    · have hα' : α = t • (-β) := by rw [smul_neg, ← hαt, neg_neg]
      exact Or.inr (eq_of_minimal_of_eq_smul hαT (hneg β hβ) hαmin hnegmin ht hα')
  · rintro (rfl | rfl)
    · exact hβI
    · exact hnegI
  have hQ : ∀ M : ℕ,
      (∀ γ : V, (γ ∈ T ∧ ∃ t : ℝ, 0 < t ∧ γ = t • β) ↔ (∃ n : ℕ, 0 < n ∧ n ≤ M ∧ γ = n • β)) →
      ∀ γ : V, γ ∈ T ↔ ∃ n : ℕ, 0 < n ∧ n ≤ M ∧ (γ = n • β ∨ γ = -(n • β)) := by
    intro M hPM γ
    constructor
    · intro hγ
      rcases hsign γ hγ with ⟨t, ht, hγt⟩ | ⟨t, ht, hγt⟩
      · obtain ⟨n, hn, hnM, hγn⟩ := (hPM γ).mp ⟨hγ, t, ht, hγt⟩
        exact ⟨n, hn, hnM, Or.inl hγn⟩
      · obtain ⟨n, hn, hnM, hγn⟩ := (hPM (-γ)).mp ⟨hneg γ hγ, t, ht, hγt⟩
        exact ⟨n, hn, hnM, Or.inr (by rw [← hγn, neg_neg])⟩
    · rintro ⟨n, hn, hnM, hγ | hγ⟩
      · exact ((hPM γ).mpr ⟨n, hn, hnM, hγ⟩).1
      · have h := hneg _ ((hPM (-γ)).mpr ⟨n, hn, hnM, by rw [hγ, neg_neg]⟩).1
        rw [neg_neg] at h
        exact h
  refine ⟨N, ⟨hN, hQ N hP⟩, ?_⟩
  rintro N' ⟨hN', hP'⟩
  apply huniq N'
  refine ⟨hN', fun γ => ⟨?_, ?_⟩⟩
  · rintro ⟨hγ, t, ht, rfl⟩
    obtain ⟨n, hn, hnN', h | h⟩ := (hP' _).mp hγ
    · exact ⟨n, hn, hnN', h⟩
    · exfalso
      rw [← Nat.cast_smul_eq_nsmul ℝ, ← neg_smul] at h
      have htn : t = -(n : ℝ) := smul_left_injective ℝ hβ0 h
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
  · rintro ⟨n, hn, hnN', rfl⟩
    exact ⟨(hP' _).mpr ⟨n, hn, hnN', Or.inl rfl⟩, n, by exact_mod_cast hn,
      (Nat.cast_smul_eq_nsmul ℝ n β).symm⟩

end Rays

/-! ## Projections of roots to a Levi flat -/

section Geometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {R : Finset E} {a : Submodule ℝ E} {h₀ : E}

/-- The reflection in a root vanishing on the Levi flat permutes the fibre of the projection
over `β`. Hence the sum of that fibre is orthogonal to the root. -/
theorem inner_sum_restrictedRoot_fibre_eq_zero (hR : IsRootSet R) (ha : a = leviSpaceOf R h₀) (β : a)
    {γ : E} (hγ : γ ∈ R) (hγ₀ : ⟪γ, h₀⟫ = 0) :
    ⟪γ, ∑ δ ∈ R.filter (fun δ => restrictedRoot a δ = β), δ⟫ = 0 := by
  set F := R.filter (fun δ => restrictedRoot a δ = β) with hF
  have hγpos : 0 < ⟪γ, γ⟫ := real_inner_self_pos.mpr (fun h => hR.1 (h ▸ hγ))
  have hpγ : restrictedRoot a γ = 0 := restrictedRoot_eq_zero_of_pairing_eq_zero ha hγ hγ₀
  let r : E → E := fun δ => δ - (2 * ⟪δ, γ⟫ / ⟪γ, γ⟫) • γ
  have hrγ (δ : E) : ⟪r δ, γ⟫ = -⟪δ, γ⟫ := by
    simp only [r, inner_sub_left, real_inner_smul_left]
    rw [div_mul_cancel₀ _ hγpos.ne']
    ring
  have hrr (δ : E) : r (r δ) = δ := by
    change r δ - (2 * ⟪r δ, γ⟫ / ⟪γ, γ⟫) • γ = δ
    rw [hrγ, mul_neg, neg_div, neg_smul, sub_neg_eq_add]
    exact sub_add_cancel δ _
  have hmaps (δ : E) (hδ : δ ∈ F) : r δ ∈ F := by
    obtain ⟨hδR, hδβ⟩ := Finset.mem_filter.mp hδ
    refine Finset.mem_filter.mpr ⟨hR.2.1 γ hγ δ hδR, ?_⟩
    have h : restrictedRoot a (r δ) =
        restrictedRoot a δ - (2 * ⟪δ, γ⟫ / ⟪γ, γ⟫) • restrictedRoot a γ := by
      simp only [r, restrictedRoot, map_sub, map_smul]
    rw [h, hpγ, smul_zero, sub_zero, hδβ]
  have hsum : ∑ δ ∈ F, ⟪γ, δ⟫ = ∑ δ ∈ F, -⟪γ, δ⟫ := by
    refine Finset.sum_nbij' r r hmaps hmaps (fun δ _ => hrr δ) (fun δ _ => hrr δ) ?_
    intro δ _
    rw [real_inner_comm (r δ) γ, hrγ, neg_neg, real_inner_comm]
  rw [Finset.sum_neg_distrib] at hsum
  rw [inner_sum]
  linarith

/-- The sum of the fibre of the projection over `β` lies in the Levi flat. -/
theorem sum_restrictedRoot_fibre_mem (hR : IsRootSet R) (ha : a = leviSpaceOf R h₀) (β : a) :
    ∑ δ ∈ R.filter (fun δ => restrictedRoot a δ = β), δ ∈ a := by
  have h : ∑ δ ∈ R.filter (fun δ => restrictedRoot a δ = β), δ ∈ leviSpaceOf R h₀ :=
    mem_leviSpaceOf_iff.mpr fun γ hγ hγ₀ => inner_sum_restrictedRoot_fibre_eq_zero hR ha β hγ hγ₀
  rw [← ha] at h
  exact h

/-- The sum of the fibre of the projection over `β` is the cardinality of the fibre times
`β`. -/
theorem sum_restrictedRoot_fibre_eq (hR : IsRootSet R) (ha : a = leviSpaceOf R h₀) (β : a) :
    ∑ δ ∈ R.filter (fun δ => restrictedRoot a δ = β), δ =
      ((R.filter (fun δ => restrictedRoot a δ = β)).card : ℝ) • (β : E) := by
  set F := R.filter (fun δ => restrictedRoot a δ = β) with hF
  have hmem : ∑ δ ∈ F, δ ∈ a := sum_restrictedRoot_fibre_mem hR ha β
  have h1 : restrictedRoot a (∑ δ ∈ F, δ) = ⟨∑ δ ∈ F, δ, hmem⟩ :=
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (K := a) ⟨_, hmem⟩
  have h2 : restrictedRoot a (∑ δ ∈ F, δ) = ∑ δ ∈ F, restrictedRoot a δ :=
    map_sum a.orthogonalProjectionOnto (fun δ => δ) F
  have h3 : ∑ δ ∈ F, restrictedRoot a δ = (F.card : ℝ) • β := by
    rw [Finset.sum_congr rfl fun δ hδ => (Finset.mem_filter.mp hδ).2, Finset.sum_const,
      Nat.cast_smul_eq_nsmul]
  have h4 := congrArg Subtype.val (h1.symm.trans (h2.trans h3))
  exact h4

/-- Distinct nonzero projected roots with positive inner product have lifts with positive
inner product, so their difference is again a nonzero projected root. -/
theorem sub_mem_restrictedRoots (hR : IsRootSet R) (ha : a = leviSpaceOf R h₀) {α β : a}
    (hαR : α ∈ restrictedRoots a R) (hβR : β ∈ restrictedRoots a R)
    (hne : α ≠ β) (hpos : 0 < ⟪α, β⟫) :
    α - β ≠ 0 ∧ α - β ∈ restrictedRoots a R := by
  have hlift : ∃ γ ∈ R, ∃ δ ∈ R,
      restrictedRoot a γ = α ∧ restrictedRoot a δ = β ∧ 0 < ⟪γ, δ⟫ := by
    by_contra hcon
    push Not at hcon
    obtain ⟨γ₁, hγ₁, hγ₁α⟩ := Finset.mem_image.mp hαR
    obtain ⟨δ₁, hδ₁, hδ₁β⟩ := Finset.mem_image.mp hβR
    have hcα : 0 < (R.filter (fun δ => restrictedRoot a δ = α)).card :=
      Finset.card_pos.mpr ⟨γ₁, Finset.mem_filter.mpr ⟨hγ₁, hγ₁α⟩⟩
    have hcβ : 0 < (R.filter (fun δ => restrictedRoot a δ = β)).card :=
      Finset.card_pos.mpr ⟨δ₁, Finset.mem_filter.mpr ⟨hδ₁, hδ₁β⟩⟩
    have hle : ⟪∑ γ ∈ R.filter (fun δ => restrictedRoot a δ = α), γ,
        ∑ δ ∈ R.filter (fun δ => restrictedRoot a δ = β), δ⟫ ≤ 0 := by
      rw [sum_inner]
      refine Finset.sum_nonpos fun γ hγ => ?_
      rw [inner_sum]
      refine Finset.sum_nonpos fun δ hδ => ?_
      obtain ⟨hγR, hγα⟩ := Finset.mem_filter.mp hγ
      obtain ⟨hδR, hδβ⟩ := Finset.mem_filter.mp hδ
      exact hcon γ hγR δ hδR hγα hδβ
    rw [sum_restrictedRoot_fibre_eq hR ha α, sum_restrictedRoot_fibre_eq hR ha β, real_inner_smul_left,
      real_inner_smul_right] at hle
    have hpos' : 0 < ⟪(α : E), (β : E)⟫ := hpos
    have hcα' : (0 : ℝ) < (R.filter (fun δ => restrictedRoot a δ = α)).card := by
      exact_mod_cast hcα
    have hcβ' : (0 : ℝ) < (R.filter (fun δ => restrictedRoot a δ = β)).card := by
      exact_mod_cast hcβ
    have hprod := mul_pos hcα' (mul_pos hcβ' hpos')
    linarith
  obtain ⟨γ, hγ, δ, hδ, hγα, hδβ, hγδ⟩ := hlift
  have hne' : γ ≠ δ := by
    rintro rfl
    exact hne (hγα.symm.trans hδβ)
  refine ⟨sub_ne_zero.mpr hne,
    Finset.mem_image.mpr ⟨γ - δ, hR.sub_mem_of_inner_pos hγ hδ hne' hγδ, ?_⟩⟩
  have h : restrictedRoot a (γ - δ) = restrictedRoot a γ - restrictedRoot a δ :=
    map_sub a.orthogonalProjectionOnto γ δ
  rw [h, hγα, hδβ]

/-- The projected roots are stable under negation. -/
theorem neg_mem_restrictedRoots (hR : IsRootSet R) {α : a} (hαR : α ∈ restrictedRoots a R) :
    -α ∈ restrictedRoots a R := by
  obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hαR
  exact Finset.mem_image.mpr ⟨-γ, hR.neg_mem hγ, map_neg a.orthogonalProjectionOnto γ⟩

/-- If the Levi flat has dimension one more than the common kernel of the roots, then any two
projected roots, the second nonzero, are proportional. -/
theorem exists_eq_smul_of_finrank_eq (ha : IsLeviSpace R a)
    (hrank : Module.finrank ℝ a = Module.finrank ℝ (centralSpace R) + 1)
    {α β : a} (hα : α ∈ restrictedRoots a R) (hβ : β ∈ restrictedRoots a R) (hβ0 : β ≠ 0) :
    ∃ c : ℝ, α = c • β := by
  have hz : centralSpace R ≤ a := centralSpace_le_of_isLeviSpace ha
  have h1 : Module.finrank ℝ ((centralSpace R)ᗮ ⊓ a : Submodule ℝ E) = 1 :=
    Submodule.finrank_add_inf_finrank_orthogonal' hz hrank.symm
  have hW : ∀ v : a, v ∈ restrictedRoots a R → (v : E) ∈ (centralSpace R)ᗮ ⊓ a := by
    intro v hv
    obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.mp hv
    refine Submodule.mem_inf.mpr ⟨?_, (restrictedRoot a ρ).property⟩
    rw [Submodule.mem_orthogonal]
    intro u hu
    rw [real_inner_comm, inner_restrictedRoot (hz hu)]
    exact (mem_centralSpace_iff.mp hu) ρ hρ
  let w : ((centralSpace R)ᗮ ⊓ a : Submodule ℝ E) := ⟨β, hW β hβ⟩
  have hw : w ≠ 0 := by
    intro h
    apply hβ0
    have h' : (β : E) = 0 := congrArg Subtype.val h
    exact Subtype.ext h'
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' w hw).mp h1 ⟨α, hW α hα⟩
  refine ⟨c, Subtype.ext ?_⟩
  have h' : c • (β : E) = (α : E) := congrArg Subtype.val hc
  exact h'.symm

/-- If the Levi flat has dimension one more than the common kernel of the roots, then some root
has a nonzero projection. -/
theorem exists_restrictedRoot_ne_zero
    (hrank : Module.finrank ℝ a = Module.finrank ℝ (centralSpace R) + 1) :
    ∃ α ∈ restrictedRoots a R, α ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have hle : a ≤ centralSpace R := by
    intro x hx
    rw [mem_centralSpace_iff]
    intro ρ hρ
    exact (restrictedRoot_eq_zero_iff_forall_inner a ρ).mp
      (hcon _ (Finset.mem_image_of_mem _ hρ)) x hx
  have h := Submodule.finrank_mono hle
  omega

end Geometry

/-- **Mœglin–Waldspurger II.1.8(4)**, Euclidean form: the nonzero projections of a root set to a
Levi flat are closed under subtraction of members with positive inner product, are partitioned
by the positive integer multiples of the indivisible ones, fill an integer interval on each
ray, and in relative rank one consist of `±β, …, ±Nβ`. -/
theorem rootIntervals : RootIntervals := by
  intro E _ _ _ R a hR ha
  obtain ⟨h₀, hah⟩ := ha
  intro T I
  have hT : ∀ x : a, x ∈ T ↔ x ≠ 0 ∧ x ∈ restrictedRoots a R := fun x => Finset.mem_erase
  have h0 : (0 : a) ∉ T := fun h => ((hT 0).mp h).1 rfl
  have hsub : ∀ α ∈ T, ∀ β ∈ T, α ≠ β → 0 < ⟪α, β⟫ → α - β ∈ T := by
    intro α hα β hβ hne hpos
    exact (hT _).mpr (sub_mem_restrictedRoots hR hah ((hT α).mp hα).2 ((hT β).mp hβ).2 hne hpos)
  refine ⟨hsub, indivisibleSystem_of_sub_mem h0 hsub,
    fun β hβ => existsUnique_interval_of_sub_mem h0 hsub hβ, fun hrank => ?_⟩
  have hneg : ∀ γ ∈ T, -γ ∈ T := by
    intro γ hγ
    obtain ⟨hγ0, hγR⟩ := (hT γ).mp hγ
    exact (hT _).mpr ⟨neg_ne_zero.mpr hγ0, neg_mem_restrictedRoots hR hγR⟩
  have hline : ∀ α ∈ T, ∀ β ∈ T, ∃ c : ℝ, α = c • β := by
    intro α hα β hβ
    exact exists_eq_smul_of_finrank_eq ⟨h₀, hah⟩ hrank ((hT α).mp hα).2 ((hT β).mp hβ).2
      ((hT β).mp hβ).1
  have hne : T.Nonempty := by
    obtain ⟨α, hαR, hα0⟩ := exists_restrictedRoot_ne_zero (R := R) (a := a) hrank
    exact ⟨α, (hT α).mpr ⟨hα0, hαR⟩⟩
  obtain ⟨β, hβI, hI, hN⟩ := rankOne_of_sub_mem h0 hsub hneg hline hne
  refine ⟨β, hβI, ?_, hN⟩
  ext α
  rw [Finset.mem_insert, Finset.mem_singleton]
  exact hI α

end Langlands.Stabilization.Local.Weighted
