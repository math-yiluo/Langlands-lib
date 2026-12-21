import Langlands.Stabilization.Local.ChamberCutoff

/-! # Chamber partitions on walls, averaging, restriction and transport -/

noncomputable section
open Classical Filter
open scoped RealInnerProductSpace

namespace Langlands.Stabilization.Local.Chamber
open GMFamily

universe u v w
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {R S : Finset E} {a : Submodule ℝ E}

private theorem interior_point (P : parabolics R a) : ∃ x : a, Positive P x := by
  obtain ⟨x, hx, hP⟩ := mem_parabolics_iff.mp P.property
  refine ⟨⟨x, hx.1⟩, fun r hr => ?_⟩
  rw [hP] at hr
  exact (mem_posSet.mp hr).2

/-- A point sufficiently far along an interior ray lies in every specified translate. -/
private theorem dominates (P : parabolics R a) {ι : Type*} [Finite ι] (y : ι → a) :
    ∃ z : a, ∀ i, Positive P (z - y i) := by
  obtain ⟨x, hx⟩ := interior_point P
  have h : ∀ᶠ t : ℝ in atTop, ∀ i, ∀ r ∈ P.val, ⟪r, (y i : E)⟫ < t * ⟪r, (x : E)⟫ := by
    refine eventually_all.mpr fun i => (eventually_all_finset _).mpr fun r hr => ?_
    filter_upwards [eventually_gt_atTop (⟪r, (y i : E)⟫ / ⟪r, (x : E)⟫)] with t ht
    exact (div_lt_iff₀ (hx r hr)).mp ht
  obtain ⟨t, ht⟩ := h.exists
  refine ⟨t • x, fun i r hr => ?_⟩
  simpa only [Submodule.coe_sub, Submodule.coe_smul_of_tower, inner_sub_right,
    real_inner_smul_right, sub_pos] using ht i r hr

/-- One translate of a chamber contains any finite union of its translates. -/
private theorem lower_vertex (P : parabolics R a) {ι : Type*} [Finite ι] (y : ι → a) :
    ∃ z : a, ∀ i x, Positive P (x - y i) → Positive P (x - z) := by
  obtain ⟨z, hz⟩ := dominates P (fun i => -y i)
  refine ⟨-z, fun i x h r hr => ?_⟩
  have h₁ := hz i r hr
  have h₂ := h r hr
  simp only [Submodule.coe_sub, Submodule.coe_neg, inner_sub_right, inner_neg_right] at h₁ h₂ ⊢
  linarith

private theorem incident_nonempty (R : Finset E) (a : Submodule ℝ E) (x : a) :
    (incident R a x).Nonempty := by
  obtain ⟨y, hy⟩ := exists_isRegular R a
  obtain ⟨t, ht, h⟩ := exists_pos_perturb R (x : E) y
  have hr : IsRegular R a ((x : E) + t • y) := by
    refine ⟨a.add_mem x.property (a.smul_mem t hy.1), fun r hr hn => ?_⟩
    rcases lt_trichotomy ⟪r, (x : E)⟫ 0 with hl | he | hg
    · exact ((h r hr).2 hl).ne
    · rw [inner_add_right, he, zero_add, real_inner_smul_right]
      exact mul_ne_zero ht.ne' (hy.2 _ hr hn)
    · exact ((h r hr).1 hg).ne'
  refine ⟨⟨_, mem_parabolics_iff.mpr ⟨_, hr, rfl⟩⟩, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, fun r hr' => ?_⟩⟩
  obtain ⟨hrR, hp⟩ := mem_posSet.mp hr'
  exact le_of_not_gt fun hn => (h r hrR).2 hn |>.not_ge hp.le

private theorem equalShare_partition (R : Finset E) (a : Submodule ℝ E) :
    IsPartition (equalShare R a) := by
  constructor
  · intro P x
    unfold equalShare
    split
    · refine ⟨by positivity, inv_le_one_of_one_le₀ ?_⟩
      exact_mod_cast Finset.card_pos.mpr (incident_nonempty R a x)
    · exact ⟨le_rfl, zero_le_one⟩
  · intro P
    obtain ⟨y, hy⟩ := interior_point P
    refine ⟨-y, fun x hx r hr => ?_⟩
    have hm : P ∈ incident R a x := by
      by_contra hn
      exact hx (ite_eq_right hn)
    rw [sub_neg_eq_add, Submodule.coe_add, inner_add_right]
    exact add_pos_of_nonneg_of_pos ((Finset.mem_filter.mp hm).2 _ hr) (hy _ hr)
  · intro x
    have hc : ((incident R a x).card : ℝ) ≠ 0 := by
      exact_mod_cast (Finset.card_pos.mpr (incident_nonempty R a x)).ne'
    simp only [equalShare, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hc]

/-- Distinct chambers have opposite signs on a root that is nonzero on the subspace. -/
private theorem opp_root (hR : ∀ r ∈ R, -r ∈ R) (P Q : parabolics R a)
    (h : P ≠ Q) : ∃ r ∈ P.val, -r ∈ Q.val := by
  obtain ⟨p, hp, hP⟩ := mem_parabolics_iff.mp P.property
  obtain ⟨q, hq, hQ⟩ := mem_parabolics_iff.mp Q.property
  rw [hP, hQ]
  have sign_change (x y : E) (hx : IsRegular R a x) (hy : IsRegular R a y)
      (r : E) (hr : r ∈ posSet R x) (hn : r ∉ posSet R y) : -r ∈ posSet R y := by
    obtain ⟨hm, hpos⟩ := mem_posSet.mp hr
    have hne : restrictedRoot a r ≠ 0 := fun e =>
      hpos.ne' ((restrictedRoot_eq_zero_iff_forall_inner a r).mp e x hx.1)
    have hneg := lt_of_le_of_ne (le_of_not_gt (fun ht => hn (mem_posSet.mpr ⟨hm, ht⟩)))
      (hy.2 r hm hne)
    exact mem_posSet.mpr ⟨hR _ hm, by rwa [inner_neg_left, neg_pos]⟩
  by_contra! hn
  apply h
  apply Subtype.ext
  rw [hP, hQ]
  ext r
  constructor
  · exact fun hr => by_contra fun h' => hn r hr (sign_change p q hp hq r hr h')
  · intro hr
    by_contra h'
    exact hn (-r) (sign_change q p hq hp r hr h') (by simpa using hr)

private theorem partition : PartitionStatement.{u} := by
  intro E _ _ _ R a hR
  refine ⟨equalShare_partition R a, fun ω hω => ?_⟩
  choose y hy using hω.support
  constructor
  · intro P
    obtain ⟨z, hz⟩ := interior_point P
    refine ⟨y P - z, fun x hx r hr => ?_⟩
    have hc : IsClosed {x : a | 0 ≤ ⟪r, ((x - y P : a) : E)⟫} :=
      isClosed_le continuous_const (by fun_prop)
    have hh : 0 ≤ ⟪r, ((x - y P : a) : E)⟫ :=
      closure_minimal (s := Function.support (ω P)) (fun t ht => (hy P t ht r hr).le) hc hx
    rw [← sub_add, Submodule.coe_add, inner_add_right]
    exact add_pos_of_nonneg_of_pos hh (hz _ hr)
  · intro P
    obtain ⟨z, hz⟩ := dominates P y
    refine ⟨z, fun x hx => ?_⟩
    rw [← hω.total x]
    symm
    apply Finset.sum_eq_single_of_mem P (Finset.mem_univ _)
    intro Q _ hQ
    by_contra hn
    obtain ⟨r, hr, hneg⟩ := opp_root hR P Q hQ.symm
    have h₁ := hz Q r hr
    have h₂ := hx r hr
    have h₃ := hy Q x hn (-r) hneg
    simp only [Submodule.coe_sub, inner_neg_left, inner_sub_right] at h₁ h₂ h₃
    linarith

private theorem partition_of_nonneg {ω : parabolics R a → a → ℝ}
    (hn : ∀ P x, 0 ≤ ω P x)
    (hs : ∀ P, ∃ y : a, ∀ x, ω P x ≠ 0 → Positive P (x - y))
    (ht : ∀ x, ∑ P, ω P x = 1) : IsPartition ω := by
  refine ⟨fun P x => ⟨hn P x, ?_⟩, hs, ht⟩
  rw [← ht x]
  exact Finset.single_le_sum (f := fun Q => ω Q x) (fun Q _ => hn Q x) (Finset.mem_univ P)

private theorem averaged (ω : parabolics R a → a → ℝ) (hω : IsPartition ω)
    (W : Type v) [Group W] [Fintype W] [MulAction W (parabolics R a)] [MulAction W a]
    (hW : ∀ (w : W) (P : parabolics R a) (x y : a),
      Positive (w • P) (w • x - w • y) ↔ Positive P (x - y)) :
    IsPartition (average W ω) ∧ Equivariant W (average W ω) := by
  choose y hy using hω.support
  constructor
  · apply partition_of_nonneg
    · intro P x
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun w _ => (hω.bounds _ _).1)
    · intro P
      obtain ⟨z, hz⟩ := lower_vertex P (fun w : W => w⁻¹ • y (w • P))
      refine ⟨z, fun x hx => ?_⟩
      obtain ⟨w, _, hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hx)
      apply hz w x
      apply (hW w P x _).mp
      rw [smul_inv_smul]
      exact hy _ _ hw
    · intro x
      have hw : (Fintype.card W : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
      unfold average
      rw [← Finset.mul_sum, Finset.sum_comm]
      have he (w : W) : ∑ P : parabolics R a, ω (w • P) (w • x) = 1 :=
        (Equiv.sum_comp (MulAction.toPerm w) (fun P => ω P (w • x))).trans (hω.total _)
      simp only [he, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, inv_mul_cancel₀ hw]
  · intro w P x
    simp only [average, ← mul_smul]
    exact congrArg ((Fintype.card W : ℝ)⁻¹ * ·)
      (Equiv.sum_comp (Equiv.mulRight w) (fun u : W => ω (u • P) (u • x)))

private theorem restricted (ω : parabolics R a → a → ℝ) (hω : IsPartition ω) (h : S ⊆ R) :
    IsPartition (restrictWeights h ω) := by
  choose y hy using hω.support
  apply partition_of_nonneg
  · intro Q x
    exact Finset.sum_nonneg fun P _ => ite_nonneg (hω.bounds _ _).1 le_rfl
  · intro Q
    obtain ⟨z, hz⟩ := lower_vertex Q y
    refine ⟨z, fun x hx => ?_⟩
    obtain ⟨P, _, hP⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
    split at hP
    next he =>
      apply hz P x
      rw [← he]
      exact fun r hr => hy P x hP r (Finset.mem_inter.mp hr).1
    next => exact (hP rfl).elim
  · intro x
    unfold restrictWeights
    rw [Finset.sum_comm]
    simpa using hω.total x

private theorem symmetry : SymmetryStatement.{u,v} := by
  intro E _ _ _ R a ω hω
  refine ⟨averaged ω hω, fun h => ⟨restricted ω hω h, ?_⟩⟩
  intro W _ _ _ _ hW he w Q x
  unfold restrictWeights
  rw [← Equiv.sum_comp (MulAction.toPerm w : Equiv.Perm ↥(parabolics R a))]
  apply Finset.sum_congr rfl
  intro P _
  have hi : w • restrictChamber h P = w • Q ↔ restrictChamber h P = Q :=
    (MulAction.toPerm w).injective.eq_iff
  simp only [MulAction.toPerm_apply, hW, he w P x, hi]

private theorem transported : TransportStatement.{u,v,w} := by
  intro E _ _ _ R a E' _ _ _ S b e t ω hω h
  refine ⟨⟨fun Q y => hω.bounds _ _, ?_, ?_⟩, ?_, ?_⟩
  · intro Q
    obtain ⟨z, hz⟩ := hω.support (e.symm Q)
    refine ⟨t z, fun y hy => ?_⟩
    simpa only [Equiv.apply_symm_apply] using (h _ _ z).mpr (hz (t.symm y) hy)
  · intro y
    exact (Equiv.sum_comp e.symm (fun P => ω P (t.symm y))).trans (hω.total _)
  · intro P x
    simp only [transport, Equiv.symm_apply_apply]
  · intro W _ _ _ he e' t' w hw hx
    funext Q y
    rw [transport, hw, hx, he, transport]

/-- The chamber functions of Mœglin–Waldspurger VIII.1.1 for finite arrangements. -/
theorem chamberCutoff : ChamberCutoffStatement.{u,v,w} :=
  ⟨partition, symmetry, transported⟩

end Langlands.Stabilization.Local.Chamber
