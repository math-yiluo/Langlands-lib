import Langlands.Endoscopy.Weighted.DensityCouplingMeasurableDiagonal
import Langlands.Endoscopy.Weighted.EqualMassJointProof
import Mathlib.Probability.CDF

/-! # Density coupling with a measurable diagonal -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace Langlands.Endoscopy.Weighted.Unramified

universe u v

/-- A finite measure on `ℝ` without atoms gives every value strictly between `0` and its
total mass to some half-line `Iic x`. -/
theorem exists_measure_Iic_eq (ρ : Measure ℝ) [IsFiniteMeasure ρ] (hρ : ∀ x, ρ {x} = 0)
    {r : ℝ≥0∞} (h0 : 0 < r) (h1 : r < ρ univ) : ∃ x, ρ (Iic x) = r := by
  set m := ρ univ with hm
  have hm0 : m ≠ 0 := (h0.trans h1).ne'
  have hmt : m ≠ ∞ := measure_ne_top ρ univ
  have hne : ρ ≠ 0 := fun h => hm0 (by rw [hm, h, Measure.coe_zero, Pi.zero_apply])
  have : NeZero ρ := ⟨hne⟩
  set P : Measure ℝ := m⁻¹ • ρ
  have hcont : Continuous (ProbabilityTheory.cdf P) := by
    refine continuous_iff_continuousAt.2 fun x => ?_
    rw [(ProbabilityTheory.monotone_cdf P).continuousAt_iff_leftLim_eq_rightLim,
      StieltjesFunction.rightLim_eq]
    refine le_antisymm ((ProbabilityTheory.monotone_cdf P).leftLim_le le_rfl) ?_
    have h := (ProbabilityTheory.cdf P).measure_singleton x
    rw [ProbabilityTheory.measure_cdf, Measure.smul_apply, hρ, smul_zero] at h
    have := ENNReal.ofReal_eq_zero.1 h.symm
    linarith
  have hrt : r ≠ ∞ := (h1.trans_le le_top).ne
  have hfin : m⁻¹ * r ≠ ∞ := ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 hm0) hrt
  set s := (m⁻¹ * r).toReal
  have hs0 : 0 < s := ENNReal.toReal_pos (mul_ne_zero (ENNReal.inv_ne_zero.2 hmt) h0.ne') hfin
  have hs1 : s < 1 := by
    have hlt : m⁻¹ * r < 1 := by
      calc m⁻¹ * r < m⁻¹ * m := (ENNReal.mul_lt_mul_iff_right (ENNReal.inv_ne_zero.2 hmt)
            (ENNReal.inv_ne_top.2 hm0)).2 h1
        _ = 1 := ENNReal.inv_mul_cancel hm0 hmt
    have := (ENNReal.toReal_lt_toReal hfin ENNReal.one_ne_top).2 hlt
    rwa [ENNReal.toReal_one] at this
  obtain ⟨a, ha⟩ := ((ProbabilityTheory.tendsto_cdf_atBot P).eventually (gt_mem_nhds hs0)).exists
  obtain ⟨b, hb⟩ := ((ProbabilityTheory.tendsto_cdf_atTop P).eventually (lt_mem_nhds hs1)).exists
  obtain ⟨x, hx⟩ := intermediate_value_univ a b hcont ⟨ha.le, hb.le⟩
  refine ⟨x, ?_⟩
  have hP := ProbabilityTheory.ofReal_cdf P x
  rw [hx, ENNReal.ofReal_toReal hfin, Measure.smul_apply, smul_eq_mul] at hP
  calc ρ (Iic x) = m * (m⁻¹ * ρ (Iic x)) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel hm0 hmt, one_mul]
    _ = m * (m⁻¹ * r) := by rw [hP]
    _ = r := by rw [← mul_assoc, ENNReal.mul_inv_cancel hm0 hmt, one_mul]

/-- In a standard Borel space, a measure without atoms gives every value between `0` and
`τ K` to some measurable subset of a measurable set `K` of finite measure. -/
theorem exists_subset_measure_eq {Y : Type v} [MeasurableSpace Y] [StandardBorelSpace Y]
    (τ : Measure Y) (hτ : ∀ y, τ {y} = 0) {K : Set Y} (hK : MeasurableSet K) (hKf : τ K ≠ ∞)
    {r : ℝ≥0∞} (hr : r ≤ τ K) : ∃ K' ⊆ K, MeasurableSet K' ∧ τ K' = r := by
  rcases eq_or_ne r 0 with rfl | h0
  · exact ⟨∅, empty_subset _, MeasurableSet.empty, measure_empty⟩
  rcases hr.lt_or_eq with hlt | rfl
  swap
  · exact ⟨K, subset_rfl, hK, rfl⟩
  obtain ⟨f, hf⟩ := exists_measurableEmbedding_real Y
  have : IsFiniteMeasure (τ.restrict K) := isFiniteMeasure_restrict.2 hKf
  set ρ : Measure ℝ := (τ.restrict K).map f
  have hρ : ∀ x, ρ {x} = 0 := fun x => by
    rw [hf.map_apply]
    refine nonpos_iff_eq_zero.1 ((Measure.restrict_apply_le K _).trans (le_of_eq ?_))
    rcases (subsingleton_singleton.preimage hf.injective).eq_empty_or_singleton with h | ⟨y, h⟩
    · rw [h, measure_empty]
    · rw [h, hτ]
  have huniv : ρ univ = τ K := by
    rw [hf.map_apply, preimage_univ, Measure.restrict_apply_univ]
  obtain ⟨x, hx⟩ := exists_measure_Iic_eq ρ hρ (pos_iff_ne_zero.2 h0) (huniv ▸ hlt)
  refine ⟨K ∩ f ⁻¹' Iic x, inter_subset_left, hK.inter (hf.measurable measurableSet_Iic), ?_⟩
  rw [← hx, hf.map_apply, Measure.restrict_apply' hK, inter_comm]

namespace MeasurableDiagonal

/-- The density section statement, under a measurable diagonal on `X`. -/
theorem densitySection : DensitySectionStatement.{u, v} := by
  intro X _ _ Y _ _ ν μ τ _ _ _ hmass T K hT hK hμT hτK d hd hcount hbound hcase hdens
  classical
  -- Choose subsets of `K` of the prescribed volumes.
  have hk : ∃ k : ℝ≥0∞ → Set Y,
      ∀ x ∈ T, k (d x) ⊆ K ∧ MeasurableSet (k (d x)) ∧ τ (k (d x)) = d x := by
    rcases hcase with hatom | hconst
    · refine ⟨fun r => if h : r ≤ τ K then
        (exists_subset_measure_eq τ hatom hK hτK h).choose else ∅, fun x hx => ?_⟩
      simp only [hbound x hx, ↓reduceDIte]
      exact (exists_subset_measure_eq τ hatom hK hτK (hbound x hx)).choose_spec
    · exact ⟨fun _ => K, fun x hx => ⟨subset_rfl, hK, (hconst x hx).symm⟩⟩
  obtain ⟨k, hk⟩ := hk
  set B : Set (X × Y) := {p | p.1 ∈ T ∧ p.2 ∈ k (d p.1)} with hBdef
  have hBunion : B = ⋃ r ∈ d '' T, (T ∩ d ⁻¹' {r}) ×ˢ k r := by
    ext ⟨x, y⟩
    simp only [hBdef, mem_ofPred_eq, mem_iUnion, mem_prod, mem_inter_iff, mem_preimage,
      mem_singleton_iff, mem_image, exists_prop]
    constructor
    · rintro ⟨hx, hy⟩
      exact ⟨d x, ⟨x, hx, rfl⟩, ⟨hx, rfl⟩, hy⟩
    · rintro ⟨r, -, ⟨hx, rfl⟩, hy⟩
      exact ⟨hx, hy⟩
  have hB : MeasurableSet B := by
    rw [hBunion]
    refine MeasurableSet.biUnion hcount fun r hr => ?_
    obtain ⟨x, hx, rfl⟩ := hr
    exact (hT.inter (hd (measurableSet_singleton _))).prod (hk x hx).2.1
  have hBsub : B ⊆ T ×ˢ K := fun p hp => ⟨hp.1, (hk p.1 hp.1).1 hp.2⟩
  have hsec : ∀ x, Prod.mk x ⁻¹' B = if x ∈ T then k (d x) else ∅ := by
    intro x
    split_ifs with hx
    · ext y
      simp [hBdef, hx]
    · ext y
      simp [hBdef, hx]
  have hsecT : ∀ x ∈ T, τ {y | (x, y) ∈ B} = d x := fun x hx => by
    change τ (Prod.mk x ⁻¹' B) = d x
    simp only [hsec x, hx, ↓reduceIte]
    exact (hk x hx).2.2
  -- Compute the first projection of the product measure on `B`.
  have hproj : MeasurePreserving Prod.fst ((μ.prod τ).restrict B) (ν.restrict T) := by
    refine ⟨measurable_fst, Measure.ext fun s hs => ?_⟩
    rw [Measure.map_apply measurable_fst hs, Measure.restrict_apply (measurable_fst hs),
      Measure.prod_apply ((measurable_fst hs).inter hB), hdens, withDensity_apply _ hs,
      Measure.restrict_restrict hs, ← lintegral_indicator (hs.inter hT)]
    refine lintegral_congr fun x => ?_
    have hpre : Prod.mk x ⁻¹' (Prod.fst ⁻¹' s ∩ B) =
        if x ∈ s then Prod.mk x ⁻¹' B else ∅ := by
      split_ifs with hxs
      · ext y
        simp [hxs]
      · ext y
        simp [hxs]
    rw [hpre, hsec x]
    by_cases hxs : x ∈ s <;> by_cases hxT : x ∈ T <;>
      simp [hxs, hxT, indicator, (hk x _).2.2]
  -- The masses outside `T` and `B` agree.
  have hνT : ν T = (μ.prod τ) B := by
    have h := congrArg (fun m : Measure X => m univ) hproj.map_eq
    rw [Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ,
      Measure.restrict_apply_univ, Measure.restrict_apply_univ] at h
    exact h.symm
  have hBfin : (μ.prod τ) B ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (measure_mono hBsub)
    rw [Measure.prod_prod]
    exact ENNReal.mul_ne_top hμT hτK
  have hcompl : ν.restrict Tᶜ univ = ((μ.prod τ).restrict Bᶜ) univ := by
    rw [Measure.restrict_apply_univ, Measure.restrict_apply_univ, measure_compl hT (hνT ▸ hBfin),
      measure_compl hB hBfin, hmass, hνT]
  obtain ⟨π₂, hπ₂⟩ := exists_joint_of_measure_univ_eq _ _ hcompl
  -- Add the graph measure to a coupling of the complements.
  set g : X × Y → X × (X × Y) := fun p => (p.1, p) with hg
  have hgm : Measurable g := measurable_fst.prodMk measurable_id
  refine ⟨B, ((μ.prod τ).restrict B).map g + π₂, hB, hBsub, hsecT, hproj, ⟨?_, ?_⟩, ?_⟩
  · refine ⟨measurable_fst, ?_⟩
    rw [Measure.map_add _ _ measurable_fst, Measure.map_map measurable_fst hgm, hπ₂.1.map_eq]
    change ((μ.prod τ).restrict B).map Prod.fst + _ = _
    rw [hproj.map_eq, Measure.restrict_add_restrict_compl hT]
  · refine ⟨measurable_snd, ?_⟩
    rw [Measure.map_add _ _ measurable_snd, Measure.map_map measurable_snd hgm, hπ₂.2.map_eq]
    change ((μ.prod τ).restrict B).map id + _ = _
    rw [Measure.map_id, Measure.restrict_add_restrict_compl hB]
  · have hP : MeasurableSet {q : X × (X × Y) |
        (q.1 ∈ T ↔ q.2 ∈ B) ∧ (q.1 ∈ T → q.1 = q.2.1)} := by
      have hA : MeasurableSet {q : X × (X × Y) | q.1 ∈ T} := measurable_fst hT
      have hA' : MeasurableSet {q : X × (X × Y) | q.2 ∈ B} := measurable_snd hB
      have hE : MeasurableSet {q : X × (X × Y) | q.1 = q.2.1} :=
        measurableSet_eq_fun measurable_fst (measurable_fst.comp measurable_snd)
      have heq : {q : X × (X × Y) | (q.1 ∈ T ↔ q.2 ∈ B) ∧ (q.1 ∈ T → q.1 = q.2.1)} =
          (({q | q.1 ∈ T} ∩ {q | q.2 ∈ B}) ∪ ({q | q.1 ∈ T}ᶜ ∩ {q | q.2 ∈ B}ᶜ)) ∩
            ({q | q.1 ∈ T}ᶜ ∪ {q | q.1 = q.2.1}) := by
        ext q
        simp only [mem_ofPred_eq, mem_inter_iff, mem_union, mem_compl_iff]
        tauto
      rw [heq]
      exact ((hA.inter hA').union (hA.compl.inter hA'.compl)).inter (hA.compl.union hE)
    rw [ae_add_measure_iff]
    constructor
    · rw [ae_map_iff hgm.aemeasurable hP, ae_restrict_iff' hB]
      refine Filter.Eventually.of_forall fun p hp => ?_
      exact ⟨iff_of_true hp.1 hp, fun _ => rfl⟩
    · have h1 : ∀ᵐ q ∂π₂, q.1 ∉ T :=
        hπ₂.1.quasiMeasurePreserving.ae (ae_restrict_mem hT.compl)
      have h2 : ∀ᵐ q ∂π₂, q.2 ∉ B :=
        hπ₂.2.quasiMeasurePreserving.ae (ae_restrict_mem hB.compl)
      filter_upwards [h1, h2] with q hq1 hq2
      exact ⟨iff_of_false hq1 hq2, fun h => absurd h hq1⟩

/-- The density coupling statement. -/
theorem densityCoupling : DensityCouplingStatement.{u, v} :=
  ⟨equalMassJoint, densitySection⟩

end MeasurableDiagonal

/-- The unrestricted section assertion fails on two points with the trivial σ-algebra.
Every measurable superset of the disagreement set must be the whole space. -/
theorem not_unrestricted_densitySection : ¬ DensitySectionStatement.{0, 0} := by
  intro h
  let : MeasurableSpace Bool := ⊥
  have hprod :
      (inferInstance : MeasurableSpace (Bool × (Bool × ℝ))) ≤
        MeasurableSpace.comap (fun p : Bool × (Bool × ℝ) => p.2.2) inferInstance := by
    show MeasurableSpace.comap Prod.fst (⊥ : MeasurableSpace Bool) ⊔
        MeasurableSpace.comap Prod.snd (MeasurableSpace.comap Prod.fst (⊥ : MeasurableSpace Bool) ⊔
          MeasurableSpace.comap Prod.snd (inferInstance : MeasurableSpace ℝ)) ≤ _
    rw [MeasurableSpace.comap_bot, MeasurableSpace.comap_sup, MeasurableSpace.comap_bot,
      MeasurableSpace.comap_bot, MeasurableSpace.comap_comp]
    simp only [bot_le, sup_of_le_right]
    rfl
  let μ : Measure Bool := Measure.dirac true
  let τ : Measure ℝ := Measure.dirac 0
  have : IsProbabilityMeasure μ := Measure.dirac.isProbabilityMeasure
  have : IsProbabilityMeasure τ := Measure.dirac.isProbabilityMeasure
  have hμ : μ Set.univ = 1 := measure_univ
  have hτ : τ Set.univ = 1 := measure_univ
  have hd : μ.withDensity (fun _ => τ Set.univ) = μ := by
    simp [hτ]
  obtain ⟨B, π, -, -, -, -, hjoint, hae⟩ := h μ μ τ
    (by rw [← Set.univ_prod_univ, Measure.prod_prod, hμ, hτ, mul_one])
    Set.univ Set.univ MeasurableSet.univ MeasurableSet.univ (by simp) (by simp [hτ])
    (fun _ => τ Set.univ) measurable_const
    ((Set.countable_singleton (τ Set.univ)).mono (by rintro _ ⟨x, -, rfl⟩; rfl))
    (fun _ _ => le_rfl) (Or.inr fun _ _ => rfl) (by rw [Measure.restrict_univ, hd])
  have huniv : π Set.univ = 1 := by
    rw [← hμ, ← hjoint.1.map_eq, Measure.map_apply measurable_fst MeasurableSet.univ]
    rfl
  have hbad : π {p | ¬ ((p.1 ∈ Set.univ ↔ p.2 ∈ B) ∧ (p.1 ∈ Set.univ → p.1 = p.2.1))} = 0 := hae
  have hsub : {p : Bool × (Bool × ℝ) | p.1 ≠ p.2.1} ⊆
      {p | ¬ ((p.1 ∈ Set.univ ↔ p.2 ∈ B) ∧ (p.1 ∈ Set.univ → p.1 = p.2.1))} := by
    intro p hp hq
    exact hp (hq.2 trivial)
  have hzero := measure_mono_null hsub hbad
  set s := {p : Bool × (Bool × ℝ) | p.1 ≠ p.2.1}
  have hm := measurableSet_toMeasurable π s
  obtain ⟨C, -, hC⟩ := (MeasurableSpace.measurableSet_comap).1 (hprod _ hm)
  have hall : toMeasurable π s = Set.univ := by
    apply Set.eq_univ_of_forall
    intro p
    have hp : (true, (false, p.2.2)) ∈ toMeasurable π s :=
      subset_toMeasurable π s (show (true : Bool) ≠ false by decide)
    rw [← hC] at hp ⊢
    exact hp
  rw [← measure_toMeasurable, hall, huniv] at hzero
  exact one_ne_zero hzero

end Langlands.Endoscopy.Weighted.Unramified
