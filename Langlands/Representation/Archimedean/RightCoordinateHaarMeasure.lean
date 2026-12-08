import Langlands.Representation.Archimedean.ConjugationInvariantCoordinateDensity
import Langlands.Representation.Archimedean.RightCoordinateMeasure
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! # The right coordinate density and Haar measure -/

noncomputable section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal Manifold Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Archimedean

open Langlands.Geometry.Manifold

private theorem exists_measure_restrict_of_compatible_cover {X J : Type*}
    [Nonempty X] [TopologicalSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X]
    (U : J → Set X) (hU : ∀ i, IsOpen (U i)) (hcover : ⋃ i, U i = univ)
    (m : J → Measure X)
    (hm : ∀ i j, (m i).restrict (U i ∩ U j) = (m j).restrict (U i ∩ U j)) :
    ∃ ν : Measure X, ∀ i, ν.restrict (U i) = (m i).restrict (U i) := by
  obtain ⟨T, hTc, hT⟩ := isOpen_iUnion_countable U hU
  rw [hcover] at hT
  have hTne : T.Nonempty := by
    rcases (show ∃ x : X, x ∈ ⋃ i ∈ T, U i from ⟨Classical.arbitrary X, hT.symm ▸ mem_univ _⟩)
      with ⟨x, hx⟩
    rcases mem_iUnion.mp hx with ⟨i, hi⟩
    exact ⟨i, (mem_iUnion.mp hi).choose⟩
  obtain ⟨k, hk⟩ := hTc.exists_eq_range hTne
  let V (n : ℕ) := U (k n)
  let W := disjointed V
  have hV : ⋃ n, V n = univ := by rw [← hT, hk, biUnion_range]
  have hW : ⋃ n, W n = univ := iUnion_disjointed.trans hV
  have hWm (n : ℕ) : MeasurableSet (W n) := MeasurableSet.disjointed
    (fun n ↦ (hU (k n)).measurableSet) n
  refine ⟨Measure.sum (fun n ↦ (m (k n)).restrict (W n)), fun i ↦ ?_⟩
  have heq (n : ℕ) :
      (m (k n)).restrict (W n ∩ U i) = (m i).restrict (W n ∩ U i) := by
    have hsub : W n ∩ U i ⊆ U (k n) ∩ U i :=
      inter_subset_inter_left _ (disjointed_subset V n)
    rw [← Measure.restrict_restrict_of_subset hsub, hm,
      Measure.restrict_restrict_of_subset hsub]
  have hdis : Pairwise (Disjoint on (fun n ↦ W n ∩ U i)) := by
    intro n p hnp
    exact (disjoint_disjointed V hnp).mono inter_subset_left inter_subset_left
  rw [Measure.restrict_sum _ (hU i).measurableSet]
  simp_rw [Measure.restrict_restrict (hU i).measurableSet, inter_comm (U i), heq]
  rw [← Measure.restrict_iUnion hdis (fun n ↦ (hWm n).inter (hU i).measurableSet),
    ← iUnion_inter, hW, univ_inter]

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G] [ChartedSpace H G]
  [MeasurableSpace F] [BorelSpace F] [MeasurableSpace G] [BorelSpace G] [LieGroup I ∞ G]
  (L : F ≃L[ℝ] E) (σ : Measure F)

/-- Translate the target of an open Lie group chart on the left. -/
def leftTranslateCoordinateChart (e : OpenPartialHomeomorph F G) (a : G) :
    OpenPartialHomeomorph F G :=
  e.trans (Homeomorph.mulLeft a).toOpenPartialHomeomorph

omit [NormedSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
  [MeasurableSpace G] [BorelSpace G] in
private theorem leftTranslateCoordinateChart_source (e : OpenPartialHomeomorph F G) (a : G) :
    (leftTranslateCoordinateChart e a).source = e.source := by
  simp [leftTranslateCoordinateChart]

omit [NormedSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
  [MeasurableSpace G] [BorelSpace G] in
private theorem leftTranslateCoordinateChart_target (e : OpenPartialHomeomorph F G) (a : G) :
    (leftTranslateCoordinateChart e a).target = (a⁻¹ * ·) ⁻¹' e.target := by
  simp [leftTranslateCoordinateChart, Homeomorph.mulLeft_symm]

omit [FiniteDimensional ℝ F] [IsTopologicalGroup G] [LieGroup I ∞ G] in
private theorem rightCoordinateMeasure_restrict_target (e : OpenPartialHomeomorph F G)
    {f : F → G} (hf : Continuous f) (hfe : EqOn f e e.source) :
    (rightCoordinateMeasure I L σ e f).restrict e.target = rightCoordinateMeasure I L σ e f := by
  ext A hA
  rw [Measure.restrict_apply hA, rightCoordinateMeasure_apply I L σ e hf
    (hA.inter e.open_target.measurableSet), rightCoordinateMeasure_apply I L σ e hf hA]
  have hpre : e.source ∩ f ⁻¹' (A ∩ e.target) = e.source ∩ f ⁻¹' A := by
    ext p
    change p ∈ e.source ∧ (f p ∈ A ∧ f p ∈ e.target) ↔ p ∈ e.source ∧ f p ∈ A
    exact ⟨fun h ↦ ⟨h.1, h.2.1⟩, fun h ↦ ⟨h.1, h.2, (hfe h.1).symm ▸ e.map_source h.1⟩⟩
  rw [hpre]

omit [FiniteDimensional ℝ F] in
private theorem map_mul_left_rightCoordinateMeasure (e : OpenPartialHomeomorph F G)
    {f : F → G} (hf : ContMDiff 𝓘(ℝ, F) I ∞ f)
    (had : ∀ a : G, |(groupTangentConjugation I a : E →L[ℝ] E).det| = 1) (a : G) :
    (rightCoordinateMeasure I L σ e f).map (a * ·) =
      rightCoordinateMeasure I L σ (leftTranslateCoordinateChart e a) (a * f ·) := by
  have hρ (p : F) : rightCoordinateDensity I L (a * f ·) p = rightCoordinateDensity I L f p := by
    have hfun : (a * f ·) = (fun q ↦ a * (f q * a) * a⁻¹) := by
      funext q
      simp [mul_assoc]
    have hfa : MDifferentiableAt 𝓘(ℝ, F) I (fun q ↦ f q * a) p :=
      (hf.mul contMDiff_const).contMDiffAt.mdifferentiableAt (by simp)
    rw [hfun, rightCoordinateDensity_conjugation I L hfa, had a, one_mul,
      rightCoordinateDensity_mul_right]
  simp only [rightCoordinateMeasure, leftTranslateCoordinateChart_source, hρ,
    Measure.map_map (measurable_const_mul a) hf.continuous.measurable, comp_def]

omit [IsTopologicalGroup G] in
private theorem exists_compact_rightCoordinateMeasure_ne_zero_ne_top [T2Space G]
    [σ.IsAddHaarMeasure] (e : OpenPartialHomeomorph F G)
    {f : F → G} (hf : ContMDiff 𝓘(ℝ, F) I ∞ f) (hfe : EqOn f e e.source)
    (he : ContMDiffOn 𝓘(ℝ, F) I ∞ e e.source)
    (hs : ContMDiffOn I 𝓘(ℝ, F) ∞ e.symm e.target) {p : F} (hp : p ∈ e.source) :
    ∃ C : Set G, IsCompact C ∧ (interior C).Nonempty ∧ C ⊆ e.target ∧
      rightCoordinateMeasure I L σ e f C ≠ 0 ∧ rightCoordinateMeasure I L σ e f C ≠ ⊤ := by
  let ρ := rightCoordinateDensity I L f
  have hloc := isLocalDiffeomorphOn_of_eqOn_openPartialHomeomorph I e he hs hfe
  have hρpos : 0 < ρ p := rightCoordinateDensity_pos I L (hloc ⟨p, hp⟩)
  have hc : ContinuousAt ρ p :=
    ((contDiffOn_rightCoordinateDensity I L hf hloc).continuousOn p hp).continuousAt
      (e.open_source.mem_nhds hp)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (e.open_source.mem_nhds hp) (hc (Ioo_mem_nhds (half_lt_self hρpos)
      (lt_add_one (ρ p)))))
  let K := Metric.closedBall p (r / 2)
  have hK : K ⊆ e.source ∩ ρ ⁻¹' Ioo (ρ p / 2) (ρ p + 1) :=
    (Metric.closedBall_subset_ball (half_lt_self hr)).trans hball
  let C := f '' K
  have hC : IsCompact C := (isCompact_closedBall _ _).image hf.continuous
  have hCe : C ⊆ e.target := by
    rintro y ⟨q, hq, rfl⟩
    rw [hfe (hK hq).1]
    exact e.map_source (hK hq).1
  have hCint : (interior C).Nonempty := by
    let O := Metric.ball p (r / 2)
    have hOK : O ⊆ K := Metric.ball_subset_closedBall
    have hOe : O ⊆ e.source := fun _ hq ↦ (hK (hOK hq)).1
    have hOE : e '' O ⊆ C := by
      rintro y ⟨q, hq, rfl⟩
      exact ⟨q, hOK hq, hfe (hOe hq)⟩
    exact (Nonempty.image e ⟨p, Metric.mem_ball_self (half_pos hr)⟩).mono
      ((e.isOpen_image_of_subset_source Metric.isOpen_ball hOe).subset_interior_iff.mpr hOE)
  have hpre : e.source ∩ f ⁻¹' C = K := by
    ext q
    constructor
    · rintro ⟨hq, z, hz, heq⟩
      have h := e.injOn (hK hz).1 hq
        ((hfe (hK hz).1).symm.trans (heq.trans (hfe hq)))
      exact h ▸ hz
    · intro hq
      exact ⟨(hK hq).1, mem_image_of_mem f hq⟩
  have hμC : rightCoordinateMeasure I L σ e f C =
      ∫⁻ q in K, ENNReal.ofReal (ρ q) ∂σ := by
    rw [rightCoordinateMeasure_apply I L σ e hf.continuous hC.measurableSet, hpre]
  have hKm : MeasurableSet K := Metric.isClosed_closedBall.measurableSet
  have hpos : 0 < σ K :=
    ((Metric.isOpen_ball.measure_pos σ ⟨p, Metric.mem_ball_self (half_pos hr)⟩).trans_le
      (measure_mono Metric.ball_subset_closedBall))
  refine ⟨C, hC, hCint, hCe, ?_, ?_⟩
  · rw [hμC]
    have hlo := lintegral_mono_ae (μ := σ.restrict K)
      (f := fun _ ↦ ENNReal.ofReal (ρ p / 2)) (g := fun q ↦ ENNReal.ofReal (ρ q))
      ((ae_restrict_iff' hKm).mpr (Eventually.of_forall fun q hq ↦
        ENNReal.ofReal_le_ofReal (hK hq).2.1.le))
    rw [lintegral_const, Measure.restrict_apply_univ] at hlo
    exact ((ENNReal.mul_pos (by positivity) hpos.ne').trans_le hlo).ne'
  · rw [hμC]
    have hhi := lintegral_mono_ae (μ := σ.restrict K)
      (f := fun q ↦ ENNReal.ofReal (ρ q)) (g := fun _ ↦ ENNReal.ofReal (ρ p + 1))
      ((ae_restrict_iff' hKm).mpr (Eventually.of_forall fun q hq ↦
        ENNReal.ofReal_le_ofReal (hK hq).2.2.le))
    rw [lintegral_const, Measure.restrict_apply_univ] at hhi
    exact (hhi.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (isCompact_closedBall _ _).measure_lt_top)).ne

variable [T2Space G] [SecondCountableTopology G] [σ.IsAddHaarMeasure]

/-- In a group with unit absolute adjoint determinant, the right coordinate
measure of a nonempty smooth chart is the restriction of a left Haar measure. -/
theorem exists_isHaarMeasure_restrict_eq_rightCoordinateMeasure
    (e : OpenPartialHomeomorph F G) {f : F → G}
    (hf : ContMDiff 𝓘(ℝ, F) I ∞ f) (hfe : EqOn f e e.source)
    (he : ContMDiffOn 𝓘(ℝ, F) I ∞ e e.source)
    (hs : ContMDiffOn I 𝓘(ℝ, F) ∞ e.symm e.target) (hn : e.source.Nonempty)
    (had : ∀ a : G, |(groupTangentConjugation I a : E →L[ℝ] E).det| = 1) :
    ∃ ν : Measure G, ν.IsHaarMeasure ∧
      ν.restrict e.target = rightCoordinateMeasure I L σ e f := by
  let φ (a : G) := leftTranslateCoordinateChart e a
  let fₐ (a : G) (p : F) := a * f p
  let U (a : G) := (φ a).target
  let m (a : G) := rightCoordinateMeasure I L σ (φ a) (fₐ a)
  let m₀ := rightCoordinateMeasure I L σ e f
  have hU (a : G) : IsOpen (U a) := (φ a).open_target
  have hUt (a : G) : U a = (a⁻¹ * ·) ⁻¹' e.target := leftTranslateCoordinateChart_target e a
  have hmap (a : G) : m₀.map (a * ·) = m a :=
    map_mul_left_rightCoordinateMeasure I L σ e hf had a
  have hfₐ (a : G) : ContMDiff 𝓘(ℝ, F) I ∞ (fₐ a) := contMDiff_const.mul hf
  have hfeₐ (a : G) : EqOn (fₐ a) (φ a) (φ a).source := by
    intro p hp
    change p ∈ (leftTranslateCoordinateChart e a).source at hp
    rw [leftTranslateCoordinateChart_source] at hp
    change a * f p = a * e p
    rw [hfe hp]
  have hsₐ (a : G) : ContMDiffOn I 𝓘(ℝ, F) ∞ (φ a).symm (U a) := by
    change ContMDiffOn I 𝓘(ℝ, F) ∞ (e.symm ∘ (a⁻¹ * ·)) (U a)
    rw [hUt]
    exact hs.comp contMDiff_mul_left.contMDiffOn fun _ hp ↦ hp
  obtain ⟨p, hp⟩ := hn
  have hefp : f p ∈ e.target := (hfe hp).symm ▸ e.map_source hp
  have hcover : ⋃ a, U a = univ := by
    apply eq_univ_of_forall
    intro y
    refine mem_iUnion.mpr ⟨y * (f p)⁻¹, ?_⟩
    rw [hUt]
    change (y * (f p)⁻¹)⁻¹ * y ∈ e.target
    simpa [mul_inv_rev, mul_assoc] using hefp
  obtain ⟨ν, hν⟩ := exists_measure_restrict_of_compatible_cover U hU hcover m
    (fun a b ↦ rightCoordinateMeasure_restrict_inter I L σ (φ a) (φ b)
      (hfₐ a) (hfₐ b) (hfeₐ a) (hfeₐ b) (hsₐ b))
  have hνm (a : G) : ν.restrict (U a) = m a :=
    (hν a).trans (rightCoordinateMeasure_restrict_target I L σ (φ a) (hfₐ a).continuous (hfeₐ a))
  have htrans (a b : G) : (m a).map (b * ·) = m (b * a) := by
    rw [← hmap a, ← hmap (b * a), Measure.map_map (measurable_const_mul b) (measurable_const_mul a)]
    congr 1
    funext x
    exact (mul_assoc b a x).symm
  have hpre (a b : G) : (b * ·) ⁻¹' U a = U (b⁻¹ * a) := by
    rw [hUt, hUt]
    ext x
    change a⁻¹ * (b * x) ∈ e.target ↔ (b⁻¹ * a)⁻¹ * x ∈ e.target
    simp [mul_inv_rev, mul_assoc]
  have : ν.IsMulLeftInvariant := ⟨fun b ↦ by
    have hres (a : G) : (ν.map (b * ·)).restrict (U a) = ν.restrict (U a) := by
      rw [Measure.restrict_map (measurable_const_mul b) (hU a).measurableSet,
        hpre, hνm, htrans, mul_inv_cancel_left, hνm]
    obtain ⟨T, hTc, hT⟩ := isOpen_iUnion_countable U hU
    have h := (Measure.restrict_biUnion_congr hTc (μ := ν.map (b * ·)) (ν := ν)).mpr
      (fun a _ ↦ hres a)
    simpa only [hT, hcover, Measure.restrict_univ] using h⟩
  have hU₁ : U 1 = e.target := by rw [hUt]; simp
  have hνe : ν.restrict e.target = m₀ := by
    rw [← hU₁, hνm, ← hmap]
    rw [show (fun x : G ↦ 1 * x) = id from funext one_mul, Measure.map_id]
  obtain ⟨C, hC, hCint, hCe, hCne, hCtop⟩ :=
    exists_compact_rightCoordinateMeasure_ne_zero_ne_top I L σ e hf hfe he hs hp
  have hνC : ν C = m₀ C := by
    rw [← hνe, Measure.restrict_apply hC.measurableSet, inter_eq_left.mpr hCe]
  exact ⟨ν, Measure.isHaarMeasure_of_isCompact_nonempty_interior ν C hC hCint
    (hνC.trans_ne hCne) (hνC.trans_ne hCtop), hνe⟩

/-- Haar measure restricted to the chart is a positive multiple of
the measure given by the right coordinate density. -/
theorem exists_haar_restrict_eq_smul_rightCoordinateMeasure [LocallyCompactSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] (e : OpenPartialHomeomorph F G) {f : F → G}
    (hf : ContMDiff 𝓘(ℝ, F) I ∞ f) (hfe : EqOn f e e.source)
    (he : ContMDiffOn 𝓘(ℝ, F) I ∞ e e.source)
    (hs : ContMDiffOn I 𝓘(ℝ, F) ∞ e.symm e.target) (hn : e.source.Nonempty)
    (had : ∀ a : G, |(groupTangentConjugation I a : E →L[ℝ] E).det| = 1) :
    ∃ c : NNReal, 0 < c ∧ μ.restrict e.target = c • rightCoordinateMeasure I L σ e f := by
  obtain ⟨ν, hν, hνe⟩ := exists_isHaarMeasure_restrict_eq_rightCoordinateMeasure
    I L σ e hf hfe he hs hn had
  refine ⟨Measure.haarScalarFactor μ ν, Measure.haarScalarFactor_pos_of_isHaarMeasure μ ν, ?_⟩
  calc
    μ.restrict e.target = (Measure.haarScalarFactor μ ν • ν).restrict e.target :=
      congrArg (fun m : Measure G ↦ m.restrict e.target) (Measure.isMulLeftInvariant_eq_smul μ ν)
    _ = _ := by rw [Measure.restrict_smul, hνe]

end Langlands.Archimedean
