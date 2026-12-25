import Langlands.Stabilization.Global.HeckeLocal

/-! # Proof of local vanishing of nonnegative character coefficients -/

noncomputable section
set_option autoImplicit false
open scoped Classical ComplexOrder

namespace Langlands.Stabilization.Global

universe i r k z y

namespace LocalFamily.Expansion.Rows

variable {A : LocalFamily.{i,r}} {P : LocalFamily.Expansion.{i,r,k,z} A}
  (R : Rows.{i,r,y,k,z} P)

/-- One bound realizes the orbit row `R.entry o` as the characters of a
compatible family on any prescribed finite list of indices. -/
theorem entry_realized_on_finset (hI : R.Interpolates) (hS : R.Sections)
    (hE : R.Expands) (o : R.Orbit) :
    ∃ b : A.Bound, ∀ U : Finset P.I, ∃ X : A.Fam, b.Contains X ∧
      ∀ l ∈ U, P.character l X = R.entry o l := by
  obtain ⟨b, V, hoV, -, hsec⟩ := hS o
  refine ⟨b, fun U => ?_⟩
  let W : Finset R.J := U.biUnion R.terms
  let S : ∀ m, Finset (R.O m) := fun m =>
    (W.image R.orbit).preimage (Sigma.mk m) sigma_mk_injective.injOn
  have hf : ∀ m, ∃ g : A.Q m, ∀ a : ↥(S m),
      (R.basis m a.val).value g = if (⟨m, a.val⟩ : R.Orbit) = o then 1 else 0 :=
    fun m => hI m (S m) _
  choose g hg using hf
  obtain ⟨X, hXb, hX⟩ := hsec W g
  have hbasis : ∀ j ∈ W, (R.basis (R.orbit j).1 (R.orbit j).2).value (g (R.orbit j).1) =
      if R.orbit j = o then 1 else 0 := by
    intro j hj
    have hmem : (R.orbit j).2 ∈ S (R.orbit j).1 := by
      simp only [S, Finset.mem_preimage, Sigma.eta]
      exact Finset.mem_image_of_mem _ hj
    simpa only [Sigma.eta] using hg (R.orbit j).1 ⟨_, hmem⟩
  have htr : ∀ j ∈ W, R.trace j X = if R.orbit j = o then 1 else 0 := by
    intro j hj
    rw [hX j hj]
    by_cases h1 : R.orbit j ∈ V
    · rw [ite_eq_left h1, hbasis j hj]
    · have h2 : R.orbit j ≠ o := fun h => h1 (h ▸ hoV)
      rw [ite_eq_right h1, ite_eq_right h2]
  refine ⟨X, hXb, fun l hl => ?_⟩
  rw [hE l X]
  unfold entry
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [htr j (Finset.mem_biUnion.mpr ⟨l, hl, hj⟩)]
  split_ifs <;> simp

/-- Under `Bounded`, the weighted orbit row `R.contribution o` has finite
support and is realized on all indices by one compatible family. -/
theorem contribution_realized (hI : R.Interpolates) (hS : R.Sections)
    (hE : R.Expands) (hB : P.Bounded) (o : R.Orbit) :
    (Function.support (R.contribution o)).Finite ∧
      ∃ X : A.Fam, ∀ l, P.term l X = R.contribution o l := by
  obtain ⟨b, hb⟩ := R.entry_realized_on_finset hI hS hE o
  obtain ⟨U, hU⟩ := hB b
  have hout : ∀ l ∉ U, R.contribution o l = 0 := by
    intro l hl
    obtain ⟨X, hXb, hX⟩ := hb {l}
    have h1 := hU X hXb l hl
    unfold Expansion.term at h1
    rw [hX l (Finset.mem_singleton_self l)] at h1
    exact h1
  refine ⟨U.finite_toSet.subset fun l hl => ?_, ?_⟩
  · by_contra h
    exact hl (hout l h)
  · obtain ⟨X, hXb, hX⟩ := hb U
    refine ⟨X, fun l => ?_⟩
    by_cases hl : l ∈ U
    · simp only [Expansion.term, contribution, hX l hl]
    · rw [hU X hXb l hl, hout l hl]

/-- If every weighted orbit row has finite support and sums to zero, then
under `FiniteBlocks` and `Triangular` all the coefficients vanish. -/
theorem coeff_eq_zero_of_rows (hFB : R.FiniteBlocks) (hT : R.Triangular)
    (hfin : ∀ o, (Function.support (R.contribution o)).Finite)
    (hsum : ∀ o, ∑' l, R.contribution o l = 0) (l₀ : P.I) : P.c l₀ = 0 := by
  by_contra hl₀
  obtain ⟨B, hoB, hBcl⟩ := hFB (R.leading l₀)
  let B' : Finset R.Orbit := B.filter fun t => ∃ l, P.c l ≠ 0 ∧ R.leading l = t
  have hB'ne : B'.Nonempty := ⟨R.leading l₀, Finset.mem_filter.mpr ⟨hoB, l₀, hl₀, rfl⟩⟩
  obtain ⟨t₁, ht₁, hmax⟩ := B'.exists_max_image R.norm hB'ne
  let B'' : Finset R.Orbit := B'.filter fun t => R.norm t = R.norm t₁
  have hB''ne : B''.Nonempty := ⟨t₁, Finset.mem_filter.mpr ⟨ht₁, rfl⟩⟩
  obtain ⟨o, ho, hmin⟩ := B''.exists_min_image R.dim hB''ne
  obtain ⟨hoB', hon⟩ := Finset.mem_filter.mp ho
  obtain ⟨hoB, l', hl', hlead⟩ := Finset.mem_filter.mp hoB'
  -- Every nonzero occurrence of `o` in a character with nonzero coefficient
  -- has a strictly positive multiplicity.
  have key : ∀ l, P.c l ≠ 0 → ∀ j ∈ R.terms l, R.orbit j = o → R.n l j ≠ 0 →
      0 < R.n l j := by
    intro l hl j hj hjo hn
    have hlB : R.leading l ∈ B := hBcl l j hj hn (hjo ▸ hoB)
    have hlB' : R.leading l ∈ B' := Finset.mem_filter.mpr ⟨hlB, l, hl, rfl⟩
    obtain ⟨h1, h2⟩ := hT l j hj hn
    rw [hjo] at h1 h2
    have hle : R.norm (R.leading l) ≤ R.norm o := hon ▸ hmax _ hlB'
    have heq : R.norm o = R.norm (R.leading l) := le_antisymm h1 hle
    obtain ⟨h3, h4⟩ := h2 heq
    have hlB'' : R.leading l ∈ B'' := Finset.mem_filter.mpr ⟨hlB', heq ▸ hon⟩
    exact h4 (le_antisymm h3 (hmin _ hlB''))
  have hsummand : ∀ l, P.c l ≠ 0 → ∀ j ∈ R.terms l,
      0 ≤ (if R.orbit j = o then R.n l j * (R.γ j : ℂ) else 0) := by
    intro l hl j hj
    split_ifs with hjo
    · by_cases hn : R.n l j = 0
      · simp [hn]
      · exact (mul_pos (key l hl j hj hjo hn) (Complex.zero_lt_real.mpr (R.positive j))).le
    · exact le_rfl
  have nonneg : ∀ l, 0 ≤ R.contribution o l := by
    intro l
    by_cases hl : P.c l = 0
    · simp [contribution, hl]
    · exact mul_nonneg (Complex.zero_le_real.mpr (P.nonneg l))
        (Finset.sum_nonneg (hsummand l hl))
  have pos : 0 < R.contribution o l' := by
    have hc : (0 : ℂ) < P.c l' :=
      Complex.zero_lt_real.mpr (lt_of_le_of_ne (P.nonneg l') (Ne.symm hl'))
    obtain ⟨hh, hhn⟩ := R.diagonal l'
    have hjo : R.orbit (R.head l') = o := hlead
    refine mul_pos hc (Finset.sum_pos' (hsummand l' hl') ⟨R.head l', hh, ?_⟩)
    rw [ite_eq_left hjo]
    exact mul_pos (key l' hl' _ hh hjo hhn) (Complex.zero_lt_real.mpr (R.positive _))
  have hts : ∑' l, R.contribution o l = ∑ l ∈ (hfin o).toFinset, R.contribution o l :=
    tsum_eq_sum fun l hl => by simpa using hl
  have hpos : 0 < ∑' l, R.contribution o l := by
    rw [hts]
    exact Finset.sum_pos' (fun l _ => nonneg l) ⟨l', by simpa using pos.ne', pos⟩
  rw [hsum o] at hpos
  exact lt_irrefl _ hpos

end LocalFamily.Expansion.Rows

/-- Arthur, Lemma 3.5.2, in the conditional form `HeckeLocalStatement`. -/
theorem heckeLocal : HeckeLocalStatement.{i,r,k,z,y} := by
  intro A P R hI hS hE
  have h2 := fun hB => R.contribution_realized hI hS hE hB
  refine ⟨R.entry_realized_on_finset hI hS hE, h2, fun hB hzero => ?_⟩
  have hsum : ∀ o, ∑' l, R.contribution o l = 0 := by
    intro o
    obtain ⟨X, hX⟩ := (h2 hB o).2
    rw [← hzero X]
    exact tsum_congr fun l => (hX l).symm
  exact ⟨hsum, fun hFB hT => R.coeff_eq_zero_of_rows hFB hT (fun o => (h2 hB o).1) hsum⟩

end Langlands.Stabilization.Global
