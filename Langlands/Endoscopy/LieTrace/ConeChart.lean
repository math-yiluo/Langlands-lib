import Langlands.Endoscopy.LieTrace.ConeAverage
import Langlands.Endoscopy.LieKernel.WeylExpChart
import Langlands.Analysis.Local.WeylChartCoordinates

/-! # Extending a local slice chart while preserving Haar measure -/

noncomputable section
namespace Langlands.Endoscopy.LieTrace.Cone
open Filter Set Metric MeasureTheory Measure NormedSpace HarmonicAnalysis ConicGerm LieAlgebra
open scoped _root_.Topology NNReal

section Patch
variable {X : Type} [NormedAddCommGroup X] [MeasurableSpace X] [BorelSpace X]

private lemma patch (μ : Measure X) {B : Set X} (hB : IsClopen B) (hc : IsCompact B)
    {f : X → X} (hf : ContinuousOn f B) (hb : BijOn f B B)
    (hm : (μ.restrict B).map f = μ.restrict B) :
    ∃ e : X ≃ₜ X, EqOn e f B ∧ μ.map e = μ := by
  classical
  let g := B.piecewise f id
  have h₁ : EqOn g f B := fun _ hx => piecewise_eq_of_mem B _ _ hx
  have h₂ : EqOn g id Bᶜ := fun _ hx => piecewise_eq_of_notMem B _ _ hx
  have hg : Continuous g := by
    have h := (hf.congr h₁).union_of_isClosed (continuousOn_id.congr h₂) hB.1 hB.2.isClosed_compl
    simpa using h
  have hg' : IsClosedMap g := by
    intro s hs
    have eq : g '' s = g '' (s ∩ B) ∪ (s ∩ Bᶜ) := by
      rw [← (h₂.mono (show s ∩ Bᶜ ⊆ Bᶜ from inter_subset_right)).image_eq_self,
        ← image_union, ← inter_union_distrib_left, union_compl_self, inter_univ]
    rw [eq]
    exact ((hc.inter_left hs).image hg).isClosed.union (hs.inter hB.2.isClosed_compl)
  have bij : Function.Bijective g := by
    have bi := hb.congr h₁.symm
    have bo := (bijOn_id Bᶜ).congr h₂.symm
    constructor
    · intro x y h
      by_cases hx : x ∈ B <;> by_cases hy : y ∈ B
      · exact bi.injOn hx hy h
      · exact (bo.mapsTo hy (h ▸ bi.mapsTo hx)).elim
      · exact (bo.mapsTo hx (h.symm ▸ bi.mapsTo hy)).elim
      · exact bo.injOn hx hy h
    · intro y
      by_cases hy : y ∈ B
      · exact bi.subset_range hy
      · exact bo.subset_range hy
  refine ⟨(Equiv.ofBijective g bij).toHomeomorphOfContinuousClosed hg hg', h₁, ?_⟩
  change μ.map g = μ
  have eq : (μ.restrict B).map g = μ.restrict B := by
    exact (Measure.map_congr ((ae_restrict_mem (μ := μ) hB.1.measurableSet).mono
      fun _ hx => h₁ hx)).trans hm
  have eq' : (μ.restrict Bᶜ).map g = μ.restrict Bᶜ := by
    have h : g =ᵐ[μ.restrict Bᶜ] id :=
      (ae_restrict_mem hB.1.measurableSet.compl).mono fun _ hx => h₂ hx
    rw [Measure.map_congr h, Measure.map_id]
  conv_lhs => rw [← μ.restrict_add_restrict_compl hB.1.measurableSet]
  rw [Measure.map_add _ _ hg.measurable, eq, eq', Measure.restrict_add_restrict_compl hB.1.measurableSet]

variable {F : Type} [NontriviallyNormedField F] [NormedSpace F X]
  [IsUltrametricDist X] [ProperSpace X]

private lemma patch_id (μ : Measure X) [μ.IsAddHaarMeasure] {f : X → X}
    (hf : HasStrictFDerivAt f (ContinuousLinearMap.id F X) 0) (h0 : f 0 = 0) :
    ∃ e : X ≃ₜ X, (∀ᶠ x in 𝓝 0, e x = f x) ∧ μ.map e = μ := by
  obtain ⟨R, hR, hm⟩ := Langlands.Analysis.local_map_restrict_eq_of_hasStrictFDerivAt μ
    (ContinuousLinearEquiv.refl F X) (f := f) (a := 0) hf
  obtain ⟨s, hs, h⟩ := hf.approximates_deriv_on_nhds (c := 1) (.inr one_pos)
  obtain ⟨r, hr, hu⟩ := nhds_basis_closedBall.mem_iff.mp hs
  have hp := lt_min hr hR
  obtain ⟨hb, hμ⟩ := hm _ ⟨hp, min_le_right _ _⟩
  change BijOn f _ (id '' closedBall (f 0) (min r R)) at hb
  change (μ.restrict _).map f = (μ.map id).restrict _ at hμ
  rw [h0, image_id] at hb
  rw [Measure.map_id] at hμ
  rw [hb.image_eq] at hμ
  obtain ⟨e, he, he'⟩ := patch μ ⟨isClosed_closedBall, IsUltrametricDist.isOpen_closedBall _ hp.ne'⟩
    (isCompact_closedBall _ _) (h.continuousOn.mono ((closedBall_subset_closedBall
      (min_le_left _ _)).trans hu)) hb hμ
  exact ⟨e, (eventually_mem_set.mpr (closedBall_mem_nhds _ hp)).mono fun _ hx => he hx, he'⟩

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace F Y] [MeasurableSpace Y] [BorelSpace Y]

lemma chart (μ : Measure Y) [μ.IsAddHaarMeasure] (S : X ≃L[F] Y) {f : X → Y}
    (hf : HasStrictFDerivAt f (S : X →L[F] Y) 0) :
    ∃ φ : X ≃ₜ Y, (∀ᶠ x in 𝓝 0, φ x = f x) ∧ (μ.map S.symm).map φ = μ := by
  let : (μ.map S.symm).IsAddHaarMeasure := S.symm.isAddHaarMeasure_map μ
  let g := fun x => S.symm (f x - f 0)
  have hg : HasStrictFDerivAt g (ContinuousLinearMap.id F X) 0 := by
    have he : (S.symm : Y →L[F] X).comp (S : X →L[F] Y) = ContinuousLinearMap.id F X := by
      ext x
      exact S.symm_apply_apply x
    rw [← he]
    exact S.symm.hasStrictFDerivAt.comp _ (hf.sub_const (f 0))
  obtain ⟨e, he, he'⟩ := patch_id (μ.map S.symm) hg (by simp [g])
  refine ⟨(e.trans S.toHomeomorph).trans (Homeomorph.addLeft (f 0)), ?_, ?_⟩
  · filter_upwards [he] with x hx
    change f 0 + S (e x) = f x
    simp [hx, g]
  · change (μ.map S.symm).map ((fun y => f 0 + y) ∘ S ∘ e) = μ
    rw [← Measure.map_map (show Measurable (fun y => f 0 + y) from (continuous_const.add continuous_id).measurable)
      (S.continuous.comp e.continuous).measurable,
      ← Measure.map_map S.continuous.measurable e.measurable, he',
      Measure.map_map S.continuous.measurable S.symm.continuous.measurable,
      show S ∘ S.symm = id by ext; simp, Measure.map_id, map_add_left_eq_self]

end Patch

section Exp
open HarmonicAnalysis.UnitConjugation
variable {F : Type} [NontriviallyNormedField F] [IsUltrametricDist F] [CharZero F]
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace F Y] [IsUltrametricDist Y]

omit [IsUltrametricDist F] [CharZero F] in
private lemma isometry_of_near_one (L : Y →L[F] Y) (h : ‖L - 1‖ < 1) : Isometry L := by
  have eq (x : Y) : ‖L x‖ = ‖x‖ := by
    by_cases hx : x = 0
    · simp [hx]
    have hlt := ((L - 1).le_opNorm x).trans_lt (mul_lt_mul_of_pos_right h (norm_pos_iff.mpr hx))
    simp only [one_mul,
      sub_eq_add_neg] at hlt
    simpa using IsUltrametricDist.norm_eq_of_add_norm_lt_max (hlt.trans_le
      (show ‖x‖ ≤ max ‖L x‖ ‖-x‖ by simp))
  exact Isometry.of_dist_eq fun x y => by rw [dist_eq_norm, dist_eq_norm, ← map_sub, eq]

variable [CompleteSpace Y]

private lemma exp_action (b : Y →L[F] Y →L[F] Y) (Q : (Y → Y) → Prop)
    (hQ : ∀ᶠ x in 𝓝 (0 : Y), ∃ k : Y → Y, (∀ y, HasSum
      (fun n : ℕ => (n.factorial : F)⁻¹ • ((b x ^ n) y)) (k y)) ∧ Q k) :
    ∀ᶠ x in 𝓝 (0 : Y), Isometry ⇑(exp (b x)) ∧ Q ⇑(exp (b x)) ∧ ∀ y, HasSum
      (fun n : ℕ => (n.factorial : F)⁻¹ • ((b x ^ n) y)) (exp (b x) y) := by
  have h := b.continuous.tendsto (0 : Y)
  rw [map_zero] at h
  have h' := (LieKernel.WeylExpChart.hasStrictFDerivAt_exp_comp b).continuousAt.tendsto
  simp only [map_zero, exp_zero] at h'
  filter_upwards [hQ, h (eball_mem_nhds _ (exponentialPositiveRadius F (Y →L[F] Y))),
    h' (ball_mem_nhds _ one_pos)] with x hx he hu
  have hs (y : Y) : HasSum (fun n : ℕ => (n.factorial : F)⁻¹ • ((b x ^ n) y))
      (exp (b x) y) := by
    let g := ContinuousLinearMap.apply F Y y
    simpa only [Function.comp_def, map_smul, g, ContinuousLinearMap.apply_apply] using
      (expSeries_hasSum_exp_of_mem_ball' (b x) he).map g g.continuous
  obtain ⟨k, hk, hq⟩ := hx
  refine ⟨isometry_of_near_one (exp (b x)) (by rw [← dist_eq_norm]; exact hu), ?_, hs⟩
  rwa [show ⇑(exp (b x)) = k from funext fun y => (hs y).unique (hk y)]

lemma exp_pair (b : Y →L[F] Y →L[F] Y) (Q : (Y → Y) → Prop)
    (hQ : ∀ᶠ x in 𝓝 (0 : Y), ∃ k : Y → Y, (∀ y, HasSum
      (fun n : ℕ => (n.factorial : F)⁻¹ • ((b x ^ n) y)) (k y)) ∧ Q k)
    (A G : Y →L[F] Y) (hAG : ∀ x y, A (b x y) = b (G x) (A y)) :
    ∀ᶠ x in 𝓝 (0 : Y), Isometry ⇑(exp (b x)) ∧ Q ⇑(exp (b x)) ∧
      Isometry ⇑(exp (b (G x))) ∧ Q ⇑(exp (b (G x))) ∧
      ∀ y, A (exp (b x) y) = exp (b (G x)) (A y) := by
  have hg := G.continuous.tendsto (0 : Y)
  rw [map_zero] at hg
  filter_upwards [exp_action b Q hQ, hg (exp_action b Q hQ)] with x hx hy
  refine ⟨hx.1, hx.2.1, hy.1, hy.2.1, fun y => ?_⟩
  have hp (n : ℕ) : A ((b x ^ n) y) = (b (G x) ^ n) (A y) := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', pow_succ', mul_apply_eq_comp,
        mul_apply_eq_comp, hAG, ih]
  have hm := (hx.2.2 y).map A A.continuous
  simp only [Function.comp_def, map_smul, hp] at hm
  exact hm.unique (hy.2.2 (A y))

end Exp

section Slice
variable {F : Type} [NontriviallyNormedField F] [IsUltrametricDist F] [CharZero F]
  [ProperSpace F] {Y : Type} [NormedAddCommGroup Y] [NormedSpace F Y] [IsUltrametricDist Y]
  [FiniteDimensional F Y] [MeasurableSpace Y] [BorelSpace Y]

lemma transverse (μ : Measure Y) [μ.IsAddHaarMeasure] (b : Y →L[F] Y →L[F] Y)
    (z : Y) (P W : Submodule F Y) (hPW : IsCompl P W) (j : P →L[F] Y)
    (hj : ∀ p : P, b (j p) z = p.val) :
    ∃ φ : P × W ≃ₜ Y, φ 0 = z ∧ (∀ᶠ x : P × W in 𝓝 0,
      φ x = exp (b (j x.1)) (z + x.2.val)) ∧
      ∃ ν : Measure (P × W), ν.IsAddHaarMeasure ∧ ν.map φ = μ := by
  have := FiniteDimensional.proper F Y
  have := FiniteDimensional.proper F P
  have := FiniteDimensional.proper F W
  let S := (Submodule.prodEquivOfIsCompl P W hPW).toContinuousLinearEquiv
  let J := (b.comp j).comp (ContinuousLinearMap.fst F P W)
  let T := W.subtypeL.comp (ContinuousLinearMap.snd F P W)
  let f := fun p : P × W => exp (J p) (z + T p)
  have hd : HasStrictFDerivAt f (S : P × W →L[F] Y) 0 := by
    have hT : HasStrictFDerivAt (fun p => z + T p) T 0 :=
      (hasStrictFDerivAt_const_add_iff z).mpr T.hasStrictFDerivAt
    refine ((LieKernel.WeylExpChart.hasStrictFDerivAt_exp_comp J).clm_apply hT).congr_fderiv ?_
    rw [map_zero, exp_zero, map_zero, add_zero]
    apply ContinuousLinearMap.ext
    intro p
    change p.2.val + b (j p.1) z = p.1.val + p.2.val
    rw [hj, add_comm]
  obtain ⟨φ, he, hm⟩ := chart μ S hd
  exact ⟨φ, he.self_of_nhds.trans (by simp [f]), he, _, S.symm.isAddHaarMeasure_map μ, hm⟩

end Slice
end Langlands.Endoscopy.LieTrace.Cone
