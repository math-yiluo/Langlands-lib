import Langlands.Endoscopy.Weighted.RaoChambers

/-! # Proof of the chamber path and coarse height statements

`raoChambers` proves `RaoChambersStatement`. A chamber path from `P` to `Q` is built by strong
induction on the number of roots positive on `P` and not on `Q`: crossing a simple wall of `P`
that is negative at a regular point of `Q` removes at least one such root and introduces no new
one. The coarse heights are the projections of the heights of chosen refining chambers; along a
path between two refinements, each crossed wall projects to a nonnegative multiple of the coarse
wall, or to zero when both refinements refine the same coarse chamber.
-/

noncomputable section
open Classical

namespace Langlands.Endoscopy.Weighted.Unramified
open GMFamily
open scoped RealInnerProductSpace

universe e

namespace RaoChambers

variable {E : Type e} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The path of length zero. -/
def nilPath {Φ : Finset E} {a : Submodule ℝ E} {P : Finset E} (hP : P ∈ parabolics Φ a) :
    ChamberPath Φ a P P where
  length := 0
  chamber := fun _ => P
  wall := Fin.elim0
  start := rfl
  finish := rfl
  valid := fun _ => hP
  adjacent := fun i => i.elim0
  leaving := fun i => i.elim0
  entering := fun i => i.elim0

/-- Prepend a step from `P` to an adjacent chamber `S` to a path from `S` to `Q`. -/
def consPath {Φ : Finset E} {a : Submodule ℝ E} {P S Q : Finset E} {v : a}
    (hP : P ∈ parabolics Φ a) (hadj : IsAdjacentAlong Φ a P S v)
    (h₁ : P \ S ⊆ P \ Q) (h₂ : S \ P ⊆ Q \ P) (h₃ : S \ Q ⊆ P \ Q) (h₄ : Q \ S ⊆ Q \ P)
    (c : ChamberPath Φ a S Q) : ChamberPath Φ a P Q where
  length := c.length + 1
  chamber := Fin.cons P c.chamber
  wall := Fin.cons v c.wall
  start := Fin.cons_zero _ _
  finish := by rw [← Fin.succ_last, Fin.cons_succ]; exact c.finish
  valid := by
    intro i
    cases i using Fin.cases with
    | zero => simp only [Fin.cons_zero]; exact hP
    | succ j => simp only [Fin.cons_succ]; exact c.valid j
  adjacent := by
    intro i
    cases i using Fin.cases with
    | zero =>
      simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ, c.start]
      exact hadj
    | succ j =>
      rw [← Fin.succ_castSucc]
      simp only [Fin.cons_succ]
      exact c.adjacent j
  leaving := by
    intro i
    cases i using Fin.cases with
    | zero =>
      simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ, c.start]
      exact h₁
    | succ j =>
      rw [← Fin.succ_castSucc]
      simp only [Fin.cons_succ]
      exact (c.leaving j).trans h₃
  entering := by
    intro i
    cases i using Fin.cases with
    | zero =>
      simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ, c.start]
      exact h₂
    | succ j =>
      rw [← Fin.succ_castSucc]
      simp only [Fin.cons_succ]
      exact (c.entering j).trans h₄

/-- A root whose restriction to `b` is `t • v` pairs with points of `b` as `t` times `v`. -/
theorem inner_eq_mul_of_restrictedRoot_eq {b : Submodule ℝ E} {v : b} {α : E} {t : ℝ}
    (ht : restrictedRoot b α = t • v) {x : E} (hx : x ∈ b) : ⟪α, x⟫ = t * ⟪(v : E), x⟫ := by
  rw [← inner_restrictedRoot hx, ht, Submodule.coe_smul, real_inner_smul_left]

section Path

variable {Φ : Finset E} {a : Submodule ℝ E}

/-- The wall vector of an adjacency is positive on the earlier chamber and negative on the
later one. -/
theorem inner_wall_pos_neg {p s : E} (hp : IsRegular Φ a p) (hs : IsRegular Φ a s) {v : a}
    (hadj : IsAdjacentAlong Φ a (posSet Φ p) (posSet Φ s) v) :
    0 < ⟪(v : E), p⟫ ∧ ⟪(v : E), s⟫ < 0 := by
  constructor
  · have h := simpleRoot_pos (R := Φ) (h := ⟨p, hp.1⟩) hadj.1
    rwa [Submodule.coe_inner] at h
  · have h := simpleRoot_pos (R := Φ) (h := ⟨s, hs.1⟩) (v := -v) hadj.2.1
    rw [Submodule.coe_inner] at h
    simp only [Submodule.coe_neg, inner_neg_left] at h
    linarith

/-- Crossing a wall of `P` that is negative at a point `q`: a root leaving is negative at `q`,
and a root entering is positive at `q`. -/
theorem step_signs {p q s : E} (hp : IsRegular Φ a p) (hq : IsRegular Φ a q)
    (hs : IsRegular Φ a s) {v : a} (hadj : IsAdjacentAlong Φ a (posSet Φ p) (posSet Φ s) v)
    (hvq : ⟪(v : E), q⟫ < 0) :
    (∀ α, α ∈ posSet Φ p → α ∉ posSet Φ s → α ∉ posSet Φ q) ∧
    (∀ α, α ∈ posSet Φ s → α ∉ posSet Φ p → α ∈ posSet Φ q) := by
  obtain ⟨hvp, hvs⟩ := inner_wall_pos_neg hp hs hadj
  have hcases : ∀ α ∈ Φ, (α ∈ posSet Φ p ↔ α ∈ posSet Φ s) ∨
      ∃ t : ℝ, restrictedRoot a α = t • v := by
    intro α hα
    by_cases ht : ∃ t : ℝ, restrictedRoot a α = t • v
    · exact Or.inr ht
    · push Not at ht
      exact Or.inl (hadj.2.2 α hα ht)
  constructor
  · intro α hαp hαs hαq
    rcases hcases α (mem_posSet_iff.mp hαp).1 with h | ⟨t, ht⟩
    · exact hαs (h.mp hαp)
    · have h1 := (mem_posSet_iff.mp hαp).2
      have h2 := (mem_posSet_iff.mp hαq).2
      rw [inner_eq_mul_of_restrictedRoot_eq ht hp.1] at h1
      rw [inner_eq_mul_of_restrictedRoot_eq ht hq.1] at h2
      nlinarith
  · intro α hαs hαp
    have hαΦ := (mem_posSet_iff.mp hαs).1
    rcases hcases α hαΦ with h | ⟨t, ht⟩
    · exact absurd (h.mpr hαs) hαp
    · have h1 := (mem_posSet_iff.mp hαs).2
      rw [inner_eq_mul_of_restrictedRoot_eq ht hs.1] at h1
      refine mem_posSet_iff.mpr ⟨hαΦ, ?_⟩
      rw [inner_eq_mul_of_restrictedRoot_eq ht hq.1]
      nlinarith

/-- Chamber paths exist, by strong induction on the number of roots positive on the starting
chamber and not on the target. -/
theorem exists_chamberPath (hΦ : IsRootSet Φ) (ha : IsLeviSpace Φ a) {Q : Finset E}
    (hQ : Q ∈ parabolics Φ a) :
    ∀ n : ℕ, ∀ P ∈ parabolics Φ a, (P \ Q).card = n → Nonempty (ChamberPath Φ a P Q) := by
  obtain ⟨q, hq, rfl⟩ := mem_parabolics_iff.mp hQ
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro P hP hn
  by_cases hPQ : P = posSet Φ q
  · subst hPQ
    exact ⟨nilPath hP⟩
  have hex : ∃ v ∈ simpleRoots a P, ⟪(v : E), q⟫ < 0 := by
    by_contra hneg
    push Not at hneg
    have hsub := posSet_subset_of_simpleRoots_nonneg hΦ hP ⟨q, hq.1⟩
      (fun i => by simpa [real_inner_comm] using hneg i i.2)
    exact hPQ (parabolic_eq_of_subset hΦ hQ (parabolics_subset_faces Φ a hP) hsub).symm
  obtain ⟨v, hv, hvq⟩ := hex
  obtain ⟨S, hS, hadj⟩ := exists_adjacentAlong hΦ ha hP hv
  obtain ⟨p, hp, rfl⟩ := mem_parabolics_iff.mp hP
  obtain ⟨s, hs, rfl⟩ := mem_parabolics_iff.mp hS
  obtain ⟨hA, hB⟩ := step_signs hp hq hs hadj hvq
  have h₁ : posSet Φ p \ posSet Φ s ⊆ posSet Φ p \ posSet Φ q := fun α hα => by
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hα
    exact Finset.mem_sdiff.mpr ⟨h1, hA α h1 h2⟩
  have h₂ : posSet Φ s \ posSet Φ p ⊆ posSet Φ q \ posSet Φ p := fun α hα => by
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hα
    exact Finset.mem_sdiff.mpr ⟨hB α h1 h2, h2⟩
  have h₃ : posSet Φ s \ posSet Φ q ⊆ posSet Φ p \ posSet Φ q := fun α hα => by
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hα
    refine Finset.mem_sdiff.mpr ⟨?_, h2⟩
    by_contra h3
    exact h2 (hB α h1 h3)
  have h₄ : posSet Φ q \ posSet Φ s ⊆ posSet Φ q \ posSet Φ p := fun α hα => by
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hα
    exact Finset.mem_sdiff.mpr ⟨h1, fun h3 => hA α h3 h2 h1⟩
  have hlt : (posSet Φ s \ posSet Φ q).card < n := by
    rw [← hn]
    apply Finset.card_lt_card
    refine (Finset.ssubset_iff_of_subset h₃).mpr ?_
    obtain ⟨α, hαP, hαv⟩ := exists_root_of_mem_simpleRoots (a := a) (P := posSet Φ p) ⟨v, hv⟩
    have hαv' : restrictedRoot a α = v := hαv
    have hαs : α ∉ posSet Φ s := fun h => by
      have h1 := (mem_posSet_iff.mp h).2
      rw [← inner_restrictedRoot (x := α) hs.1, hαv'] at h1
      linarith [(inner_wall_pos_neg hp hs hadj).2]
    exact ⟨α, Finset.mem_sdiff.mpr ⟨hαP, hA α hαP hαs⟩,
      fun h => hαs (Finset.mem_sdiff.mp h).1⟩
  obtain ⟨c⟩ := ih _ hlt (posSet Φ s) hS rfl
  exact ⟨consPath hP hadj h₁ h₂ h₃ h₄ c⟩

end Path

/-- **Chamber paths.** -/
theorem chamberPath : ChamberPathStatement.{e} := by
  intro E _ _ _ Φ a hΦ ha P hP Q hQ
  exact exists_chamberPath hΦ ha hQ _ P hP rfl

section Heights

variable {Φ : Finset E} {a L : Submodule ℝ E}

/-- Telescoping along a chamber path from `P` to `P'`: if every root positive on `P` and not on
`P'` projects to `L` as a nonnegative multiple of `u`, then so does the difference of the
projected heights. -/
theorem exists_starProjection_sub_eq_smul (hL : L ≤ a) {H : Finset E → a}
    (hH : IsPositiveOrthogonalSet Φ a (-H)) {P P' : Finset E} (c : ChamberPath Φ a P P')
    {u : E} (hu : ∀ α ∈ P \ P', ∃ s : ℝ, 0 ≤ s ∧ L.starProjection α = s • u) :
    ∃ r : ℝ, 0 ≤ r ∧ L.starProjection (H P' : E) - L.starProjection (H P : E) = r • u := by
  have key : ∀ i : Fin (c.length + 1), ∃ r : ℝ, 0 ≤ r ∧
      L.starProjection (H (c.chamber i) : E) - L.starProjection (H P : E) = r • u := by
    intro i
    induction i using Fin.induction with
    | zero => exact ⟨0, le_rfl, by rw [c.start, sub_self, zero_smul]⟩
    | succ i ih =>
      obtain ⟨r, hr, hri⟩ := ih
      obtain ⟨r', hr', hr'i⟩ := hH _ (c.valid _) _ (c.valid _) _ (c.adjacent i)
      obtain ⟨α, hαS, hαv⟩ := exists_root_of_mem_simpleRoots (a := a)
        (P := c.chamber i.castSucc) ⟨c.wall i, (c.adjacent i).1⟩
      have hαv' : restrictedRoot a α = c.wall i := hαv
      have hαT : α ∉ c.chamber i.succ := by
        obtain ⟨t, ht, hteq⟩ := mem_parabolics_iff.mp (c.valid i.succ)
        have hmem : -c.wall i ∈ simpleRoots a (posSet Φ t) := hteq ▸ (c.adjacent i).2.1
        have hneg := simpleRoot_pos (R := Φ) (h := ⟨t, ht.1⟩) hmem
        rw [Submodule.coe_inner] at hneg
        simp only [Submodule.coe_neg, inner_neg_left] at hneg
        rw [hteq]
        intro hα
        have h1 := (mem_posSet_iff.mp hα).2
        rw [← inner_restrictedRoot (x := α) ht.1, hαv'] at h1
        linarith
      obtain ⟨s, hs, hsu⟩ := hu α (c.leaving i (Finset.mem_sdiff.mpr ⟨hαS, hαT⟩))
      have hstep : H (c.chamber i.succ) = H (c.chamber i.castSucc) + r' • c.wall i := by
        have h := hr'i
        simp only [Pi.neg_apply, neg_sub_neg] at h
        exact sub_eq_iff_eq_add'.mp h
      have hw : L.starProjection (c.wall i : E) = L.starProjection α := by
        rw [← hαv']
        exact congrArg Subtype.val (restrictedRoot_nested hL α)
      refine ⟨r + r' * s, add_nonneg hr (mul_nonneg hr' hs), ?_⟩
      rw [hstep, Submodule.coe_add, Submodule.coe_smul, map_add, map_smul, hw, hsu,
        add_sub_right_comm, hri, smul_smul, ← add_smul]
  obtain ⟨r, hr, h⟩ := key (Fin.last _)
  exact ⟨r, hr, by rw [← c.finish]; exact h⟩

/-- A root positive on `P` and not on `P'` is nonnegative at a point whose positive roots lie in
`P`, and nonpositive at a point whose positive roots lie in `P'`. -/
theorem inner_signs_of_mem_sdiff (hΦ : IsRootSet Φ) {P P' : Finset E}
    (hP : P ∈ parabolics Φ a) {x x' : E} (h : posSet Φ x ⊆ P) (h' : posSet Φ x' ⊆ P')
    {α : E} (hα : α ∈ P \ P') : 0 ≤ ⟪α, x⟫ ∧ ⟪α, x'⟫ ≤ 0 := by
  obtain ⟨hαP, hαP'⟩ := Finset.mem_sdiff.mp hα
  obtain ⟨p, -, rfl⟩ := mem_parabolics_iff.mp hP
  have hαΦ := (mem_posSet_iff.mp hαP).1
  constructor
  · by_contra hneg
    push Not at hneg
    have hmem : -α ∈ posSet Φ p := h (mem_posSet_iff.mpr
      ⟨neg_mem_rootSet hΦ hαΦ, by rw [inner_neg_left]; linarith⟩)
    have h1 := (mem_posSet_iff.mp hmem).2
    have h2 := (mem_posSet_iff.mp hαP).2
    rw [inner_neg_left] at h1
    linarith
  · by_contra hpos
    push Not at hpos
    exact hαP' (h' (mem_posSet_iff.mpr ⟨hαΦ, hpos⟩))

/-- Two chambers of `a` refining the same chamber of `L` have the same projected heights. -/
theorem starProjection_heights_eq (hΦ : IsRootSet Φ) (ha : IsLeviSpace Φ a) (hL : L ≤ a)
    {H : Finset E → a} (hH : IsPositiveOrthogonalSet Φ a (-H)) {x : E} (hx : IsRegular Φ L x)
    {P P' : Finset E} (hP : P ∈ parabolics Φ a) (hP' : P' ∈ parabolics Φ a)
    (h : posSet Φ x ⊆ P) (h' : posSet Φ x ⊆ P') :
    L.starProjection (H P : E) = L.starProjection (H P' : E) := by
  have hPΦ : P ⊆ Φ := Finset.mem_powerset.mp (Finset.mem_filter.mp hP).1
  obtain ⟨c⟩ := exists_chamberPath hΦ ha hP' _ P hP rfl
  obtain ⟨r, -, hr⟩ := exists_starProjection_sub_eq_smul hL hH c (u := 0) (fun α hα => by
    refine ⟨0, le_rfl, ?_⟩
    rw [smul_zero]
    obtain ⟨h1, h2⟩ := inner_signs_of_mem_sdiff hΦ hP h h' hα
    have hzero : restrictedRoot L α = 0 := by
      by_contra hne
      exact hx.2 α (hPΦ (Finset.mem_sdiff.mp hα).1) hne (le_antisymm h2 h1)
    change ((restrictedRoot L α : L) : E) = 0
    rw [hzero, Submodule.coe_zero])
  rw [smul_zero, sub_eq_zero] at hr
  exact hr.symm

/-- Between refinements of adjacent chambers of `L`, a root positive on the earlier refinement
and not on the later one projects to `L` as a nonnegative multiple of the wall vector. -/
theorem starProjection_mem_ray (hΦ : IsRootSet Φ) {x x' : E} (hx : IsRegular Φ L x)
    (hx' : IsRegular Φ L x') {u : L}
    (hadj : IsAdjacentAlong Φ L (posSet Φ x) (posSet Φ x') u)
    {P P' : Finset E} (hP : P ∈ parabolics Φ a) (h : posSet Φ x ⊆ P) (h' : posSet Φ x' ⊆ P')
    {α : E} (hα : α ∈ P \ P') : ∃ s : ℝ, 0 ≤ s ∧ L.starProjection α = s • (u : E) := by
  obtain ⟨h1, h2⟩ := inner_signs_of_mem_sdiff hΦ hP h h' hα
  have hαΦ : α ∈ Φ :=
    Finset.mem_powerset.mp (Finset.mem_filter.mp hP).1 (Finset.mem_sdiff.mp hα).1
  have hux : 0 < ⟪(u : E), x⟫ := (inner_wall_pos_neg hx hx' hadj).1
  by_cases ht : ∃ t : ℝ, restrictedRoot L α = t • u
  · obtain ⟨t, ht⟩ := ht
    refine ⟨t, ?_, ?_⟩
    · rw [inner_eq_mul_of_restrictedRoot_eq ht hx.1] at h1
      by_contra htneg
      push Not at htneg
      nlinarith
    · change ((restrictedRoot L α : L) : E) = t • (u : E)
      rw [ht, Submodule.coe_smul]
  · exfalso
    push Not at ht
    have hne : restrictedRoot L α ≠ 0 := fun h0 => ht 0 (by rw [h0, zero_smul])
    have hpos : 0 < ⟪α, x⟫ := lt_of_le_of_ne h1 (hx.2 α hαΦ hne).symm
    have hneg : ⟪α, x'⟫ < 0 := lt_of_le_of_ne h2 (hx'.2 α hαΦ hne)
    have hmem : α ∈ posSet Φ x' :=
      (hadj.2.2 α hαΦ ht).mp (mem_posSet_iff.mpr ⟨hαΦ, hpos⟩)
    linarith [(mem_posSet_iff.mp hmem).2]

end Heights

/-- The projection to `L` of the height of a chosen chamber of `a` containing `C`, and `0` when
there is none. -/
def projectedHeight (Φ : Finset E) (a L : Submodule ℝ E) (H : Finset E → a) (C : Finset E) : L :=
  if h : ∃ P ∈ parabolics Φ a, C ⊆ P then L.orthogonalProjectionOnto (H h.choose : E) else 0

/-- When `C` has a refining chamber, its projected height is the projection of the height of the
chosen one. -/
theorem coe_projectedHeight {Φ : Finset E} {a L : Submodule ℝ E} {H : Finset E → a}
    {C : Finset E} (h : ∃ P ∈ parabolics Φ a, C ⊆ P) :
    (projectedHeight Φ a L H C : E) = L.starProjection (H h.choose : E) := by
  rw [projectedHeight, dite_eq_left h]
  rfl

/-- **Coarse heights.** -/
theorem coarseHeights : CoarseHeightsStatement.{e} := by
  intro E _ _ _ Φ a hΦ ha H hH L
  have hL : L.val ≤ a := by
    obtain ⟨F, -, hF⟩ := Finset.mem_image.mp L.prop
    rw [← hF]
    exact inf_le_left
  have hext : ∀ C ∈ parabolics Φ L.val, ∃ P ∈ parabolics Φ a, C ⊆ P :=
    fun C hC => exists_fine_parabolic_extension hL hC
  refine ⟨projectedHeight Φ a L.val H, ?_, ?_⟩
  · intro C hC C' hC' u hadj
    obtain ⟨x, hx, rfl⟩ := mem_parabolics_iff.mp hC
    obtain ⟨x', hx', rfl⟩ := mem_parabolics_iff.mp hC'
    have he := hext _ hC
    have he' := hext _ hC'
    obtain ⟨c⟩ := exists_chamberPath hΦ ha he'.choose_spec.1 _ _ he.choose_spec.1 rfl
    obtain ⟨r, hr, hreq⟩ := exists_starProjection_sub_eq_smul hL hH c (u := (u : E))
      (fun α hα => starProjection_mem_ray hΦ hx hx' hadj he.choose_spec.1 he.choose_spec.2
        he'.choose_spec.2 hα)
    refine ⟨r, hr, ?_⟩
    rw [Pi.neg_apply, Pi.neg_apply, neg_sub_neg]
    apply Subtype.ext
    rw [Submodule.coe_sub, Submodule.coe_smul, coe_projectedHeight he, coe_projectedHeight he']
    exact hreq
  · intro x hx S hS hsub
    have he := hext _ (posSet_mem_parabolics hx)
    rw [coe_projectedHeight he]
    exact starProjection_heights_eq hΦ ha hL hH hx he.choose_spec.1 hS he.choose_spec.2 hsub

end RaoChambers

/-- **MW II.1.5, chamber paths and projections of the orbit heights.** -/
theorem raoChambers : RaoChambersStatement.{e} :=
  ⟨RaoChambers.chamberPath, RaoChambers.coarseHeights⟩

end Langlands.Endoscopy.Weighted.Unramified
