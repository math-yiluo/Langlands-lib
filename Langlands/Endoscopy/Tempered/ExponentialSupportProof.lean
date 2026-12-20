import Langlands.Endoscopy.Tempered.ExponentialSupportStatement
import Langlands.Analysis.UltrametricMatrixPower

/-! # Detecting transitive support by the matrix exponential -/

noncomputable section
open scoped Topology Matrix.Norms.Elementwise NNReal
namespace Langlands.Endoscopy.Tempered
open Filter NormedSpace GeneralLinear HarmonicAnalysis.UnitConjugation

namespace ExpSupport

universe u
variable {F : Type u} [NontriviallyNormedField F] [CharZero F] [IsUltrametricDist F]
  {n : ℕ}

private abbrev Mat (n : ℕ) (F : Type u) := Matrix (Fin n) (Fin n) F

private local instance supRing : NormedRing (Mat n F) :=
  { (Matrix.normedAddCommGroup : NormedAddCommGroup (Mat n F)),
    (inferInstance : Ring (Mat n F)) with norm_mul_le := UltrametricMatrix.norm_mul_le }

private local instance supAlgebra : NormedAlgebra F (Mat n F) :=
  { (inferInstance : Algebra F (Mat n F)) with norm_smul_le := fun c X => (norm_smul c X).le }

variable [CompleteSpace F]

private local instance supComplete : @CompleteSpace (Mat n F) supRing.toUniformSpace :=
  inferInstanceAs (CompleteSpace (Fin n → Fin n → F))

omit [CharZero F] [IsUltrametricDist F] [CompleteSpace F] in
private theorem pow_support (R : Fin n → Fin n → Prop)
    (hR : ∀ i j k, R i j → R j k → R i k) (X : Mat n F)
    (h : ∀ i j, ¬ R i j → X i j = 0) (m : ℕ) :
    ∀ i j, ¬ R i j → (X ^ (m + 1)) i j = 0 := by
  induction m with
  | zero => simpa using h
  | succ m ih =>
    intro i j hij
    rw [pow_succ, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hik : R i k
    · rw [h k j (fun hkj => hij (hR _ _ _ hik hkj)), mul_zero]
    · rw [ih i k hik, zero_mul]

private theorem forward (R : Fin n → Fin n → Prop)
    (hR : ∀ i j k, R i j → R j k → R i k) (X : Mat n F)
    (hx : X ∈ Metric.eball 0 (expSeries F (Mat n F)).radius)
    (h : ∀ i j, ¬ R i j → X i j = 0) :
    ∀ i j, ¬ R i j → (exp X - 1) i j = 0 := by
  have ht := (hasSum_nat_add_iff' 1).mpr (expSeries_hasSum_exp_of_mem_ball' X hx)
  simp only [Finset.sum_range_one, Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero,
    one_smul] at ht
  intro i j hij
  have hc : IsClosed {z : Mat n F | z i j = 0} :=
    isClosed_eq (continuous_id.matrix_elem i j) continuous_const
  apply hc.mem_of_tendsto ht
  filter_upwards with s
  change (∑ m ∈ s, (((m + 1).factorial : F)⁻¹) • X ^ (m + 1)) i j = 0
  rw [Matrix.sum_apply]
  exact Finset.sum_eq_zero fun m _ => by rw [Matrix.smul_apply, pow_support R hR X h m i j hij,
    smul_zero]

private theorem local_support :
    ∀ᶠ X : Mat n F in 𝓝 0, ∀ R : Fin n → Fin n → Prop,
      (∀ i j k, R i j → R j k → R i k) →
      ((∀ i j, ¬ R i j → (exp X - 1) i j = 0) ↔ (∀ i j, ¬ R i j → X i j = 0)) := by
  classical
  let u (X : Mat n F) := exp X - 1 - X
  have hr := exponentialPositiveRadius F (Mat n F)
  have hd : HasStrictFDerivAt (fun x : Mat n F => exp x - 1) (1 : Mat n F →L[F] Mat n F) 0 :=
    (hasStrictFDerivAt_exp_zero_of_radius_pos hr).sub_const 1
  let c : ℝ≥0 := 1 / 2
  obtain ⟨U, hU, happ⟩ := hd.approximates_deriv_on_nhds (c := c) (Or.inr (by norm_num [c]))
  have hLip : LipschitzOnWith c u U := happ.lipschitzOnWith
  have hNear : U ∩ Metric.eball (0 : Mat n F) (expSeries F (Mat n F)).radius ∈ 𝓝 (0 : Mat n F) :=
    inter_mem hU (Metric.eball_mem_nhds _ hr)
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.mp hNear
  filter_upwards [Metric.ball_mem_nhds (0 : Mat n F) hε] with X hX
  intro R hR
  refine ⟨fun hx => ?_, forward R hR X (hεU hX).2⟩
  -- Erasing entries outside R keeps Y in the same ball, for every choice of R.
  let Y : Mat n F := Matrix.of fun i j => if R i j then X i j else 0
  have hy : ∀ i j, ¬ R i j → Y i j = 0 := by
    intro i j h
    simp [Y, h]
  have hle : ‖Y‖ ≤ ‖X‖ := by
    apply (Matrix.norm_le_iff (norm_nonneg X)).mpr
    intro i j
    by_cases h : R i j
    · simpa [Y, h] using Matrix.norm_entry_le_entrywise_sup_norm X (i := i) (j := j)
    · simp [Y, h]
  have hY : Y ∈ Metric.ball 0 ε := by
    rw [Metric.mem_ball, dist_zero_right] at hX ⊢
    exact hle.trans_lt hX
  have he := forward R hR Y (hεU hY).2 hy
  have heq : X = Y := by
    by_contra h
    have hb := hLip.dist_le_mul X (hεU hX).1 Y (hεU hY).1
    rw [dist_eq_norm, dist_eq_norm] at hb
    have hlt := hb.trans_lt (mul_lt_of_lt_one_left (norm_pos_iff.mpr (sub_ne_zero.mpr h))
      (show (c : ℝ) < 1 by norm_num [c]))
    -- Off R the nonlinear remainder cancels X - Y. On R the difference X - Y vanishes.
    apply hlt.not_ge
    apply (Matrix.norm_le_iff (norm_nonneg _)).mpr
    intro i j
    by_cases hij : R i j
    · simp [Y, hij]
    · have ht : (u X - u Y) i j = -((X - Y) i j) := by
        unfold u
        rw [Matrix.sub_apply, Matrix.sub_apply, Matrix.sub_apply (exp Y - 1), hx i j hij,
          he i j hij, Matrix.sub_apply, zero_sub, zero_sub, neg_sub_neg, neg_sub]
      rw [← norm_neg, ← ht]
      exact Matrix.norm_entry_le_entrywise_sup_norm _
  exact heq.symm ▸ hy

private theorem conjugate (g : GeneralLinear n F) (X : Mat n F) :
    exp (g.val * X * (g⁻¹).val) = g.val * exp X * (g⁻¹).val := by
  let a : Mat n F ≃ₐ[F] Mat n F :=
    MulSemiringAction.toAlgEquiv F _ (ConjAct.toConjAct g)
  have h := congrArg (· + (1 : Mat n F)) (map_exp_sub_one a X)
  simp only [map_sub, map_one, sub_add_cancel] at h
  exact h.symm

end ExpSupport

open ExpSupport in
/-- The local support criterion and its triangular cases, together with the global
conjugation and nilpotent identities for the exponential. -/
theorem exponentialSupport : ExponentialSupportStatement := by
  intro F _ _ _ _ n
  refine ⟨?_, ?_, ?_⟩
  · rintro X ⟨k, hk⟩
    rw [IsNilpotent.exp_eq_sum hk, NormedSpace.exp_eq_tsum_rat]
    change (∑' i : ℕ, (i.factorial : ℚ)⁻¹ • X ^ i) = _
    rw [tsum_eq_sum (s := Finset.range k)]
    intro i hi
    rw [pow_eq_zero_of_le (Nat.le_of_not_lt (Finset.mem_range.not.mp hi)) hk, smul_zero]
  · exact conjugate
  · filter_upwards [local_support (F := F) (n := n)] with X hX
    refine ⟨hX, fun g hg => ⟨?_, ?_⟩⟩
    · have h := hX (· < ·) (fun _ _ _ => lt_trans)
      simp only [not_lt, ← hg] at h
      rw [← h]
      change g.val.IsUpperTriangular ∧ (∀ i, g.val i i = 1) ↔ _
      constructor
      · rintro ⟨ht, hd⟩ i j hij
        rcases hij.eq_or_lt with he | hl
        · subst j; simp [hd]
        · rw [Matrix.sub_apply, ht hl, Matrix.one_apply_ne hl.ne', sub_zero]
      · intro h'
        constructor
        · intro i j hij
          change j < i at hij
          have hv := h' i j (le_of_lt hij)
          rwa [Matrix.sub_apply, Matrix.one_apply_ne (Ne.symm (ne_of_lt hij)), sub_zero] at hv
        · intro i
          simpa [sub_eq_zero] using h' i i le_rfl
    · have h := hX (· ≥ ·) (fun _ _ _ h₁ h₂ => h₂.trans h₁)
      simp only [not_le, ← hg] at h
      rw [← h, mem_lowerTriangularSubgroup_iff]
      exact forall_congr' fun i => forall_congr' fun j => forall_congr' fun hij => by
        rw [Matrix.sub_apply, Matrix.one_apply_ne (ne_of_lt hij), sub_zero]

end Langlands.Endoscopy.Tempered
