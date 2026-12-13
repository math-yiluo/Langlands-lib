import Langlands.Representation.RealReductive.LocalJacobianVolumeBoundStatement
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Topology.Compactness.Lindelof
open MeasureTheory Filter Set Topology
open scoped ENNReal Function

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v

private theorem overlapBound {X : Type u} {E : Type v} [MeasurableSpace E]
    (ν : Measure E) {B : Set E} (hB : MeasurableSet B) {r : E → Set X} {N : ℕ}
    (hr : ∀ y ∈ B, (r y).Finite ∧ (r y).ncard ≤ N)
    (U : ℕ → Set X) (hu : Pairwise (Disjoint on U))
    (V : ℕ → Set E) (hv : ∀ n, MeasurableSet (V n)) (hb : ∀ n, V n ⊆ B)
    (hrel : ∀ n, ∀ y ∈ V n, ∃ x ∈ U n, x ∈ r y) :
    ∑' n, ν (V n) ≤ N * ν B := by
  classical
  calc
    _ = ∫⁻ y, ∑' n, (V n).indicator 1 y ∂ν := by
      rw [lintegral_tsum (f := fun n => (V n).indicator 1)
        (fun n => (measurable_const.indicator (hv n)).aemeasurable)]
      exact tsum_congr fun n => (lintegral_indicator_one (hv n)).symm
    _ ≤ ∫⁻ y, B.indicator (fun _ => (N : ℝ≥0∞)) y ∂ν := by
      apply lintegral_mono
      intro y
      dsimp only
      by_cases hy : y ∈ B
      · rw [indicator_of_mem hy, ENNReal.tsum_eq_iSup_sum]
        refine iSup_le fun s => ?_
        simp only [Set.indicator, Pi.one_apply, Finset.sum_boole, Nat.cast_le]
        let t := s.filter (fun n => y ∈ V n)
        have hmem (i : t) : y ∈ V i.val := (Finset.mem_filter.mp i.property).2
        choose f hfu hfr using fun i : t => hrel i.val y (hmem i)
        have hinj : Function.Injective f := by
          intro i j he
          by_contra h
          have hne : i.val ≠ j.val := fun h' => h (Subtype.ext h')
          exact disjoint_left.mp (hu hne) (hfu i) (he.symm ▸ hfu j)
        have hle := Set.ncard_le_ncard_of_injOn f (s := Set.univ)
          (fun i _ => hfr i) hinj.injOn (hr y hy).1
        simpa only [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_coe]
          using hle.trans (hr y hy).2
      · have he (n : ℕ) : y ∉ V n := fun h => hy (hb n h)
        simp [hy, he]
    _ = _ := lintegral_indicator_const hB _

variable {X : Type u} [TopologicalSpace X] [SecondCountableTopology X]
  [MeasurableSpace X]

private theorem measureBoundOfLocal {E : Type v} [MeasurableSpace E]
    (μ : Measure X) (ν : Measure E) {S : Set X} {B : Set E} (hB : MeasurableSet B)
    {r : E → Set X} {N : ℕ} (hr : ∀ y ∈ B, (r y).Finite ∧ (r y).ncard ≤ N) (D : ℝ≥0∞)
    (h : ∀ x ∈ S, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      ∀ T ⊆ U, @MeasurableSet X (borel X) T → ∃ V : Set E, MeasurableSet V ∧ V ⊆ B ∧
        (∀ y ∈ V, ∃ x ∈ T, x ∈ r y) ∧ μ T ≤ D * ν V) :
    μ S ≤ D * (N * ν B) := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | hs
  · simp
  have : Nonempty S := hs.to_subtype
  choose U ho hx ht using fun x : S => h x x.property
  obtain ⟨f, hf⟩ := (HereditarilyLindelofSpace.isLindelof S).indexed_countable_subcover U ho
    (fun x hx' => mem_iUnion.mpr ⟨⟨x, hx'⟩, hx _⟩)
  let W := fun n => U (f n)
  have hw (n : ℕ) : @MeasurableSet X (borel X) (W n) :=
    MeasurableSpace.GenerateMeasurable.basic _ (ho (f n))
  choose V hv hb hr' hm using fun n => ht (f n) _ (disjointed_subset W n)
    (MeasurableSet.disjointed hw n)
  calc
    μ S ≤ μ (⋃ n, disjointed W n) := measure_mono (by rwa [iUnion_disjointed])
    _ ≤ ∑' n, μ (disjointed W n) := measure_iUnion_le _
    _ ≤ ∑' n, D * ν (V n) := ENNReal.tsum_le_tsum hm
    _ ≤ _ := by
      rw [ENNReal.tsum_mul_left]
      exact mul_le_mul_right (overlapBound ν hB hr _ (disjoint_disjointed W) V hv hb hr') D

/-- Local Jacobians suffice when the points over each coordinate value are
uniformly bounded across all the charts. -/
theorem localJacobianVolumeBound
    (X : Type u) [TopologicalSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [OpensMeasurableSpace X]
    (E : Type v) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] : LocalJacobianVolumeBoundStatement X E := by
  intro μ ν hν w S B hB r N hr K C _ _ h
  apply measureBoundOfLocal _ _ hB hr
  intro x hx
  obtain ⟨hw, φ, ψ, hφ, h0, hopen, ⟨V, hV, hμ⟩, hrel, hψ, hlt⟩ := h x hx
  have hdet : (fderiv ℝ ψ 0).det ≠ 0 := by
    intro he
    simp [he] at hlt
  let e := (fderiv ℝ ψ 0).toContinuousLinearEquivOfDetNeZero hdet
  have hd : HasFDerivAt ψ (e : E →L[ℝ] E) 0 := (hψ.differentiableAt one_ne_zero).hasFDerivAt
  let p := hψ.toOpenPartialHomeomorph ψ hd one_ne_zero
  have hp : p.source ∈ 𝓝 (0 : E) :=
    p.open_source.mem_nhds (hψ.mem_toOpenPartialHomeomorph_source hd one_ne_zero)
  obtain ⟨a, ha, ha'⟩ := exists_between hlt
  let J := fun t => ENNReal.ofReal |(fderiv ℝ ψ t).det|
  have hj : Tendsto J (𝓝 0) (𝓝 (J 0)) :=
    ENNReal.tendsto_ofReal ((ContinuousLinearMap.continuous_det.tendsto _).comp
      (hψ.continuousAt_fderiv one_ne_zero)).abs
  have hja : ∀ᶠ t in 𝓝 (0 : E), a < ENNReal.ofReal C * J t :=
    (ENNReal.Tendsto.const_mul hj (Or.inr ENNReal.ofReal_ne_top)).eventually
      (lt_mem_nhds ha')
  have hgood : ∀ᶠ t in 𝓝 (0 : E), t ∈ V ∧ t ∈ p.source ∧ ψ t ∈ B ∧ φ t ∈ r (ψ t) ∧
      HasFDerivAt ψ (fderiv ℝ ψ t) t ∧ a ≤ ENNReal.ofReal C * J t := by
    filter_upwards [hV, hp, hrel, hψ.eventually (by simp), hja] with t ht ht' hr' hd' hj'
    exact ⟨ht, ht', hr'.1, hr'.2, (hd'.differentiableAt one_ne_zero).hasFDerivAt, hj'.le⟩
  obtain ⟨W, hW, ho, hw0⟩ := mem_nhds_iff.mp hgood
  obtain ⟨U, hU, hu, hxu⟩ := mem_nhds_iff.mp
    (inter_mem (hopen W (ho.mem_nhds hw0)) (hw (gt_mem_nhds ha)))
  refine ⟨U, hu, hxu, ?_⟩
  intro T ht htb
  have htm : MeasurableSet T := OpensMeasurableSpace.borel_le _ htb
  let A := W ∩ φ ⁻¹' T
  have ham : MeasurableSet A := ho.measurableSet.inter
    (OpensMeasurableSpace.borel_le _ (hφ.borel_measurable htb))
  have heq : φ '' A = T := by
    ext z
    constructor
    · rintro ⟨t, ⟨_, hz⟩, rfl⟩
      exact hz
    · intro hz
      obtain ⟨t, htw, rfl⟩ := (hU (ht hz)).1
      exact ⟨t, ⟨htw, hz⟩, rfl⟩
  have hai : InjOn ψ A := p.injOn.mono (fun t ht' => (hW ht'.1).2.1)
  have had (t) (ht' : t ∈ A) : HasFDerivWithinAt ψ (fderiv ℝ ψ t) A t :=
    (hW ht'.1).2.2.2.2.1.hasFDerivWithinAt
  refine ⟨ψ '' A, measurable_image_of_fderivWithin ham had hai, ?_, ?_, ?_⟩
  · rintro _ ⟨t, ht', rfl⟩
    exact (hW ht'.1).2.2.1
  · rintro _ ⟨t, ht', rfl⟩
    exact ⟨φ t, ht'.2, (hW ht'.1).2.2.2.1⟩
  have harea : a * ν A ≤ ENNReal.ofReal C * ν (ψ '' A) := by
    rw [← lintegral_abs_det_fderiv_eq_addHaar_image ν ham had hai, ← setLIntegral_const,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact setLIntegral_mono' ham fun t ht' => (hW ht'.1).2.2.2.2.2
  have hm := hμ A (fun t ht' => (hW ht'.1).1) ham
  rw [heq] at hm
  calc
    μ.withDensity w T = ∫⁻ z in T, w z ∂μ := withDensity_apply _ htm
    _ ≤ ∫⁻ _ in T, a ∂μ := setLIntegral_mono' htm fun z hz => le_of_lt (hU (ht hz)).2
    _ = a * μ T := setLIntegral_const _ _
    _ ≤ a * (ENNReal.ofReal K * ν A) := by gcongr
    _ = ENNReal.ofReal K * (a * ν A) := mul_left_comm _ _ _
    _ ≤ ENNReal.ofReal K * (ENNReal.ofReal C * ν (ψ '' A)) := by gcongr
    _ = _ := by ac_rfl

end Langlands.RealReductive
