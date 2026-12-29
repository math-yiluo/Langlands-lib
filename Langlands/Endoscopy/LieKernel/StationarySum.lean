import Langlands.Endoscopy.LieKernel.StationaryLocal

/-! # Summing local contributions after cancellation -/

noncomputable section
namespace Langlands.Endoscopy.LieKernel.Stationary

open MeasureTheory Set Filter Topology Function

variable {F V X ι : Type*} [NontriviallyNormedField F] [NormedAddCommGroup V]
  [NormedSpace F V] [IsUltrametricDist V] [MeasurableSpace X] [TopologicalSpace X]
  [TopologicalSpace.SeparableSpace X] [BorelSpace X] [Fintype ι]
  {ν : Measure X} {j : X → V}

omit [IsUltrametricDist V] [MeasurableSpace X] [TopologicalSpace.SeparableSpace X] [BorelSpace X] in
/-- Separate the finitely many centres in the orbit variable. -/
private theorem neighborhoods (hj : Continuous j) (z : ι → X) (hz : Injective (j ∘ z)) :
    ∃ K : ℝ, 0 < K ∧ ∃ O : ι → Set X, (∀ i, O i ∈ 𝓝 (z i)) ∧
      Pairwise (Disjoint on O) ∧ (∀ i, ∀ p ∈ O i, ‖j p‖ ≤ K) := by
  have ht : ∀ᶠ K : ℝ in atTop, ∀ i, ‖j (z i)‖ < K :=
    eventually_all.mpr fun _ => eventually_gt_atTop _
  obtain ⟨K, hK, hk⟩ := ((eventually_gt_atTop (0 : ℝ)).and ht).exists
  let O := fun i => {p | ‖j p‖ < K ∧ ∀ l, i ≠ l → dist (j p) (j (z i)) < dist (j p) (j (z l))}
  refine ⟨K, hK, O, ?_, ?_, fun _ _ h => h.1.le⟩
  · intro i
    apply Filter.Eventually.and ((hj.norm.continuousAt).eventually (gt_mem_nhds (hk i)))
    apply eventually_all.mpr
    intro l
    by_cases hil : i = l
    · exact Eventually.of_forall fun _ h => (h hil).elim
    · have h : dist (j (z i)) (j (z i)) < dist (j (z i)) (j (z l)) := by
        rw [dist_self]
        exact dist_pos.mpr (hz.ne hil)
      have ht := (isOpen_lt (hj.dist (continuous_const (y := j (z i))))
          (hj.dist (continuous_const (y := j (z l))))).mem_nhds (x := z i) h
      filter_upwards [ht] with p hp _ using hp
  · intro i l hil
    exact disjoint_left.mpr fun _ hi hl => (hi.2 l hil).not_ge (hl.2 i hil.symm).le

/-- Cancellation plus separate evaluations near all critical points give a single
formula independent of the radial cutoff outside a bounded region. -/
theorem sum_patches (hj : Continuous j) (δ : V →L[F] V)
    (z : ι → X) (hz : Injective (j ∘ z)) (f : F → V → ℂ) (E : ι → F → ℂ)
    (hsep : ∀ U : Set X, IsOpen U → (∀ i, z i ∈ U) →
      ∃ σ : ℝ, 0 < σ ∧ ∀ p, ‖δ (j p)‖ ^ 2 ≤ σ * ‖j p‖ → p ∈ U)
    (hc : ∀ᶠ d : ℝ in 𝓝[>] 0, ∃ C : ℝ, 0 < C ∧
      ∀ (a : F), a ≠ 0 → ∀ (p : X), C * ‖j p‖ < ‖a‖ * ‖δ (j p)‖ ^ 2 →
      ∀ A : V → ℂ, (∀ u v, ‖u‖ = ‖v‖ → A u = A v) →
      (∫ q in j ⁻¹' Metric.closedBall (j p) (d * ‖δ (j p)‖), A (j q) * f a (j q) ∂ν) = 0)
    (hp : ∀ i, ∀ O ∈ 𝓝 (z i), ∃ s : Set X, IsOpen s ∧ z i ∈ s ∧ s ⊆ O ∧
      ∀ᶠ C : ℝ in atTop, ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ a : F, ‖a‖ * r ^ 2 = C →
        ∀ g : X → ℂ, Integrable g ν → (∀ p ∈ s, ‖δ (j p)‖ ≤ r → g p = f a (j p)) →
        (∫ p in s ∩ {p | ‖δ (j p)‖ ≤ r}, g p ∂ν) = E i a) :
    ∃ K : ℝ, 0 < K ∧ ∃ R : ℝ, 0 < R ∧ ∀ a : F, R < ‖a‖ →
      ∀ A : V → ℂ, (∀ u v, ‖u‖ = ‖v‖ → A u = A v) → (∀ v, ‖v‖ ≤ K → A v = 1) →
      Integrable (fun q => A (j q) * f a (j q)) ν →
      (∫ q, A (j q) * f a (j q) ∂ν) = ∑ i, E i a := by
  obtain ⟨K, hK, O, hO, hd, hk⟩ := neighborhoods hj z hz
  choose s hs hz' hsO he using fun i => hp i (O i) (hO i)
  obtain ⟨σ, hσ, h⟩ := hsep (⋃ i, s i) (isOpen_iUnion hs) fun i => mem_iUnion.mpr ⟨i, hz' i⟩
  have hb : ∀ p, ‖δ (j p)‖ ^ 2 ≤ σ * ‖j p‖ → ‖j p‖ ≤ K := by
    intro p hδ
    obtain ⟨i, hi⟩ := mem_iUnion.mp (h p hδ)
    exact hk i p (hsO i hi)
  obtain ⟨B, hB, hloc⟩ := localize_gradient hj δ hσ hK hb f hc
  obtain ⟨C, hC, heC⟩ := ((eventually_ge_atTop B).and (eventually_all.mpr he)).exists
  have ht : ∀ᶠ r : ℝ in 𝓝[>] 0, r * ‖δ‖ < σ := by
    apply Eventually.filter_mono nhdsWithin_le_nhds
    exact (continuousAt_id.mul continuousAt_const).eventually (gt_mem_nhds (by simpa))
  obtain ⟨R, hR, hr⟩ := choose_radius (hB.trans_le hC) (ht.and (eventually_all.mpr heC))
  refine ⟨K, hK, max B R, lt_max_of_lt_left hB, ?_⟩
  intro a ha A hA hA' hi
  obtain ⟨r, hr₀, har, hσr, he'⟩ := hr ‖a‖ (lt_of_le_of_lt (le_max_right _ _) ha)
  let T := {p | ‖δ (j p)‖ ≤ r}
  have hcov : T = ⋃ i, s i ∩ T := by
    rw [← iUnion_inter]
    symm
    apply inter_eq_right.mpr
    intro p hp'
    apply h
    calc
      _ = ‖δ (j p)‖ * ‖δ (j p)‖ := sq _
      _ ≤ r * (‖δ‖ * ‖j p‖) := mul_le_mul hp' (δ.le_opNorm _) (norm_nonneg _) hr₀.le
      _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hσr.le (norm_nonneg _)
  have hmeas : MeasurableSet T := measurableSet_le (δ.continuous.comp hj).norm.measurable
    measurable_const
  have hdis : Pairwise (Disjoint on fun i => s i ∩ T) := fun i l hil =>
    (hd hil).mono (inter_subset_left.trans (hsO i)) (inter_subset_left.trans (hsO l))
  rw [hloc a r ((le_max_left _ _).trans ha.le) hr₀ (har.symm ▸ hC) A hA hi]
  change (∫ p in T, A (j p) * f a (j p) ∂ν) = _
  rw [hcov,
    integral_iUnion_fintype (fun i => (hs i).measurableSet.inter hmeas) hdis
      (fun _ => hi.integrableOn)]
  apply Finset.sum_congr rfl
  intro i _
  apply he' i a har _ hi
  intro p hp' _
  rw [hA' _ (hk i p (hsO i hp')), one_mul]

end Langlands.Endoscopy.LieKernel.Stationary
