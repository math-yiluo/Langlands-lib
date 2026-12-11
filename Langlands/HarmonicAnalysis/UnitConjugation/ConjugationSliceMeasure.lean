import Langlands.HarmonicAnalysis.UnitConjugation.RegularSet
import Langlands.HarmonicAnalysis.LinearBallPushforward
import Langlands.HarmonicAnalysis.UltrametricBallPushforward
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Topology.Piecewise

/-! # Compact additive Haar pushforward in a transverse conjugation chart -/

noncomputable section

namespace Langlands.HarmonicAnalysis.UnitConjugation

open ContinuousLinearMap Filter Function MeasureTheory Metric Set _root_.Topology
open scoped NNReal ENNReal RightActions

universe u v

private theorem map_small_ball_of_strictSubmersion
    {F E Y : Type*} [NontriviallyNormedField F] [ProperSpace F]
    [NormedAddCommGroup E] [NormedSpace F E] [FiniteDimensional F E] [IsUltrametricDist E]
    [NormedAddCommGroup Y] [NormedSpace F Y] [FiniteDimensional F Y]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Y] [BorelSpace Y]
    (μ : Measure E) [μ.IsAddHaarMeasure] (ν : Measure Y) [ν.IsAddHaarMeasure]
    (Φ : E → Y) (hΦ : Continuous Φ) (a : E) (D : E →L[F] Y)
    (hD : HasStrictFDerivAt Φ D a) (hSurj : Surjective D) (U : Set E) (hU : U ∈ 𝓝 a) :
    ∃ r : ℝ, 0 < r ∧ closedBall a r ⊆ U ∧
      ∃ (B : Set Y) (c : ℝ≥0), IsCompact B ∧ IsOpen B ∧ 0 < c ∧ B ⊆ Φ '' closedBall a r ∧
        Measure.map Φ (μ.restrict (closedBall a r)) = c • ν.restrict B := by
  have : ProperSpace E := FiniteDimensional.proper F E
  have : ProperSpace Y := FiniteDimensional.proper F Y
  obtain ⟨s, hs⟩ := D.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hSurj)
  have hDs (y : Y) : D (s y) = y := DFunLike.congr_fun hs y
  let ε : ℝ≥0 := (‖s‖₊ + 1)⁻¹
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hεs : ‖s‖₊ * ε < 1 := by
    rw [show ε = (‖s‖₊ + 1)⁻¹ from rfl, ← div_eq_mul_inv]
    exact (div_lt_one (by positivity)).mpr (lt_add_one _)
  obtain ⟨W, hW, hApprox⟩ := hD.approximates_deriv_on_nhds (.inr hε)
  obtain ⟨R, hR, hWR⟩ := Metric.mem_nhds_iff.mp (inter_mem hW hU)
  let r := R / 2
  have hr : 0 < r := half_pos hR
  have hball : closedBall a r ⊆ W ∩ U := (closedBall_subset_ball (half_lt_self hR)).trans hWR
  let k (x : E) := s (Φ x - D x)
  have hk : Continuous k := s.continuous.comp (hΦ.sub D.continuous)
  have hLip : LipschitzOnWith (‖s‖₊ * ε) k (closedBall a r) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    have h := hApprox x (hball hx).1 y (hball hy).1
    have hsub : Φ x - D x - (Φ y - D y) = Φ x - Φ y - D (x - y) := by
      rw [map_sub]
      abel
    rw [dist_eq_norm, ← map_sub, hsub]
    exact (s.le_opNorm _).trans (by
      simpa only [NNReal.coe_mul, coe_nnnorm, dist_eq_norm, mul_assoc] using
        mul_le_mul_of_nonneg_left h (norm_nonneg s))
  let b := a + k a
  let B := D '' closedBall b r
  obtain ⟨hBc, hBo, c, hc⟩ := map_restrict_closedBall_linear μ ν D hSurj b hr
  have hmap : Measure.map Φ (μ.restrict (closedBall a r)) = c • ν.restrict B := by
    have heq : Φ = D ∘ (fun x => x + k x) := by
      funext x
      change Φ x = D (x + s (Φ x - D x))
      rw [map_add, hDs]
      abel
    have hk' : Measurable (fun x : E => x + k x) := (continuous_id.add hk).measurable
    rw [heq, ← Measure.map_map D.continuous.measurable hk',
      map_closedBall_add_perturbation μ a hr.le hLip hεs hk, hc]
  have hpos : 0 < c := by
    by_contra! hn
    have hz : c = 0 := le_antisymm hn bot_le
    have h := congrArg (fun m : Measure Y => m univ) hmap
    rw [Measure.map_apply hΦ.measurable MeasurableSet.univ, preimage_univ,
      Measure.restrict_apply_univ, hz, zero_smul] at h
    exact (IsUltrametricDist.isOpen_closedBall a hr.ne').measure_ne_zero μ
      ⟨a, mem_closedBall_self hr.le⟩ (by simpa using h)
  let I := Φ '' closedBall a r
  have hI : IsCompact I := (isCompact_closedBall a r).image hΦ
  have hzero : (c • ν.restrict B) Iᶜ = 0 := by
    have hEmpty : Φ ⁻¹' Iᶜ ∩ closedBall a r = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      exact fun x hx => hx.1 (mem_image_of_mem _ hx.2)
    rw [← hmap, Measure.map_apply hΦ.measurable hI.isClosed.isOpen_compl.measurableSet,
      Measure.restrict_apply (hI.isClosed.isOpen_compl.measurableSet.preimage hΦ.measurable),
      hEmpty, measure_empty]
  have hsubset : B ⊆ I := by
    intro y hy
    by_contra hy'
    have hopen : IsOpen (Iᶜ ∩ B) := hI.isClosed.isOpen_compl.inter hBo
    have hn : (Iᶜ ∩ B).Nonempty := ⟨y, hy', hy⟩
    have hνpos : 0 < ν (Iᶜ ∩ B) := hopen.measure_pos ν hn
    rw [Measure.smul_apply, Measure.restrict_apply hI.isClosed.isOpen_compl.measurableSet] at hzero
    change (c : ℝ≥0∞) * ν (Iᶜ ∩ B) = 0 at hzero
    exact (mul_ne_zero (ENNReal.coe_ne_zero.mpr hpos.ne') hνpos.ne') hzero
  exact ⟨r, hr, fun _ hp => (hball hp).2, B, c, hBc, hBo, hpos, hsubset, hmap⟩

/-- Conjugation of a slice point in ambient additive coordinates. -/
def sliceConjugation (F : Type u) [Field F] (A : Type v) [Ring A] [Algebra F A]
    (C : Submodule F A) (p : A × C) : A :=
  p.1 * (p.2 : A) * Ring.inverse p.1

variable (F : Type u) [NontriviallyNormedField F] [ProperSpace F]
  (A : Type v) [NormedRing A] [NormedAlgebra F A] [FiniteDimensional F A]
  [IsUltrametricDist A] [MeasurableSpace A] [BorelSpace A]

/-- A small product ball of additive unit coordinates and a transverse linear slice
pushes Haar measure to a positive multiple of Haar on a compact open subset of its image. -/
def ConjugationSliceMeasureStatement
    (F : Type u) [NontriviallyNormedField F] [ProperSpace F] (A : Type v) [NormedRing A]
    [NormedAlgebra F A] [FiniteDimensional F A] [IsUltrametricDist A] [MeasurableSpace A]
    [BorelSpace A] : Prop :=
  ∀ (C : Submodule F A) (x : C) (U : Set C), U ∈ 𝓝 x →
    LinearMap.range (adjointEndomorphism F (x : A)) ⊔ C = ⊤ →
    ∀ (μ : Measure A) [μ.IsAddHaarMeasure] (νC : Measure C) [νC.IsAddHaarMeasure],
      ∃ r : ℝ, 0 < r ∧ closedBall (1 : A) r ⊆ {a | IsUnit a} ∧ closedBall x r ⊆ U ∧
        ∃ (B : Set A) (c : ℝ≥0), IsCompact B ∧ IsOpen B ∧ 0 < c ∧
          B ⊆ sliceConjugation F A C '' (closedBall (1 : A) r ×ˢ closedBall x r) ∧
          Measure.map (sliceConjugation F A C)
            ((μ.restrict (closedBall (1 : A) r)).prod (νC.restrict (closedBall x r))) =
            c • μ.restrict B

/-- The unit coordinates in the conjugation chart can be confined to a
prescribed neighborhood of the identity. -/
def ConjugationSliceMeasureWithinStatement
    (F : Type u) [NontriviallyNormedField F] [ProperSpace F] (A : Type v) [NormedRing A]
    [NormedAlgebra F A] [FiniteDimensional F A] [IsUltrametricDist A] [MeasurableSpace A]
    [BorelSpace A] : Prop :=
  ∀ (C : Submodule F A) (x : C) (U : Set C), U ∈ 𝓝 x →
    ∀ N : Set A, N ∈ 𝓝 (1 : A) →
    LinearMap.range (adjointEndomorphism F (x : A)) ⊔ C = ⊤ →
    ∀ (μ : Measure A) [μ.IsAddHaarMeasure] (νC : Measure C) [νC.IsAddHaarMeasure],
      ∃ r : ℝ, 0 < r ∧ closedBall (1 : A) r ⊆ {a | IsUnit a} ∧
        closedBall (1 : A) r ⊆ N ∧ closedBall x r ⊆ U ∧
        ∃ (B : Set A) (c : ℝ≥0), IsCompact B ∧ IsOpen B ∧ 0 < c ∧
          B ⊆ sliceConjugation F A C '' (closedBall (1 : A) r ×ˢ closedBall x r) ∧
          Measure.map (sliceConjugation F A C)
            ((μ.restrict (closedBall (1 : A) r)).prod (νC.restrict (closedBall x r))) =
            c • μ.restrict B

theorem conjugationSliceMeasureWithin : ConjugationSliceMeasureWithinStatement F A := by
  classical
  intro C x U hU N hN htrans μ _ νC _
  have : ProperSpace A := FiniteDimensional.proper F A
  have : ProperSpace C := FiniteDimensional.proper F C
  have : CompleteSpace A := FiniteDimensional.complete F A
  have : IsUltrametricDist (A × C) := by
    constructor
    intro p q r
    simp only [Prod.dist_eq]
    exact max_le
      ((IsUltrametricDist.dist_triangle_max p.1 q.1 r.1).trans
        (max_le_max (le_max_left _ _) (le_max_left _ _)))
      ((IsUltrametricDist.dist_triangle_max p.2 q.2 r.2).trans
        (max_le_max (le_max_right _ _) (le_max_right _ _)))
  let p₀ : A × C := (1, x)
  let a := fst F A C
  let b := C.subtype.toContinuousLinearMap.comp (snd F A C)
  obtain ⟨δ, hδ, hδunit⟩ :=
    Metric.mem_nhds_iff.mp (Units.nhds (1 : Aˣ))
  let K := closedBall (1 : A) (δ / 2)
  have hK : IsClopen K := IsUltrametricDist.isClopen_closedBall _ (half_pos hδ).ne'
  have hKunit : K ⊆ {a : A | IsUnit a} :=
    (closedBall_subset_ball (half_lt_self hδ)).trans hδunit
  let W : Set (A × C) := Prod.fst ⁻¹' K
  have hW : IsClopen W := ⟨hK.1.preimage continuous_fst, hK.2.preimage continuous_fst⟩
  have hp₀ : p₀ ∈ W := mem_closedBall_self (half_pos hδ).le
  let Φ := W.piecewise (sliceConjugation F A C) (fun _ => 0)
  have hΦ : Continuous Φ := by
    apply continuous_piecewise
    · simp [hW.frontier_eq]
    · rw [hW.1.closure_eq]
      intro p hp
      obtain ⟨g, hg⟩ := hKunit hp
      have hi : ContinuousAt (Ring.inverse : A → A) p.1 := by
        rw [← hg]
        exact (hasStrictFDerivAt_ringInverse (𝕜 := F) g).continuousAt
      exact ((continuous_fst.mul (continuous_subtype_val.comp continuous_snd)).continuousAt.mul
        (hi.comp continuous_fst.continuousAt)).continuousWithinAt
    · exact continuousOn_const
  have hi := (hasStrictFDerivAt_ringInverse (𝕜 := F) (1 : Aˣ)).comp p₀ a.hasStrictFDerivAt
  have hDeriv := (a.hasStrictFDerivAt (x := p₀).mul' b.hasStrictFDerivAt).mul' hi
  have hEventually : sliceConjugation F A C =ᶠ[𝓝 p₀] Φ :=
    Filter.Eventually.mono (hW.2.mem_nhds hp₀ : ∀ᶠ p in 𝓝 p₀, p ∈ W) fun p hp =>
      (piecewise_eq_of_mem W _ _ hp).symm
  have hD := hDeriv.congr_of_eventuallyEq hEventually
  have hSurj : ∃ D : A × C →L[F] A, HasStrictFDerivAt Φ D p₀ ∧ Surjective D := by
    refine ⟨_, hD, ?_⟩
    intro w
    have hw : w ∈ LinearMap.range (adjointEndomorphism F (x : A)) ⊔ C :=
      htrans.symm ▸ Submodule.mem_top
    obtain ⟨z, hz, y, hy, hsum⟩ := Submodule.mem_sup.mp hw
    obtain ⟨t, rfl⟩ := hz
    refine ⟨(-t, ⟨y, hy⟩), ?_⟩
    simp only [a, b, p₀, Pi.mul_apply, coe_fst', coe_snd', add_apply, ContinuousLinearMap.comp_apply,
      LinearMap.coe_toContinuousLinearMap', Submodule.subtype_apply, smul_apply,
      smul_eq_mul, op_smul_eq_mul, neg_apply, inv_one, Units.val_one,
      mulLeftRight_apply, Ring.inverse_one, one_mul, mul_one]
    rw [← hsum, adjointEndomorphism_apply]
    noncomm_ring
  obtain ⟨D, hD', hs⟩ := hSurj
  let m := μ.prod νC
  have : m.IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  let S := W ∩ (Prod.fst ⁻¹' N ∩ Prod.snd ⁻¹' U)
  have hS : S ∈ 𝓝 p₀ :=
    inter_mem (hW.2.mem_nhds hp₀) (inter_mem (continuous_fst.continuousAt hN)
      (continuous_snd.continuousAt hU))
  obtain ⟨r, hr, hrS, B, c, hBc, hBo, hc, hsub, hmap⟩ :=
    map_small_ball_of_strictSubmersion m μ Φ hΦ p₀ D hD' hs S hS
  have hball : closedBall p₀ r = closedBall (1 : A) r ×ˢ closedBall x r :=
    (closedBall_prod_same (1 : A) x r).symm
  have heq (p : A × C) (hp : p ∈ closedBall p₀ r) :
      Φ p = sliceConjugation F A C p :=
    piecewise_eq_of_mem W _ _ (hrS hp).1
  have hfst {a' : A} (ha : a' ∈ closedBall (1 : A) r) : (a', x) ∈ closedBall p₀ r := by
    rw [hball]
    exact ⟨ha, mem_closedBall_self hr.le⟩
  refine ⟨r, hr, fun a' ha => hKunit (hrS (hfst ha)).1,
    fun a' ha => (hrS (hfst ha)).2.1, ?_, B, c, hBc, hBo, hc, ?_, ?_⟩
  · intro y hy
    have hp : ((1 : A), y) ∈ closedBall p₀ r := by
      rw [hball]
      exact ⟨mem_closedBall_self hr.le, hy⟩
    exact (hrS hp).2.2
  · intro a' ha
    obtain ⟨p, hp, rfl⟩ := hsub ha
    exact ⟨p, hball ▸ hp, (heq p hp).symm⟩
  · have hm : m.restrict (closedBall p₀ r) = (μ.restrict (closedBall (1 : A) r)).prod
        (νC.restrict (closedBall x r)) := by
      rw [hball, ← Measure.prod_restrict]
    rw [← hm, ← hmap]
    apply Measure.map_congr
    filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet] with p hp
    exact (heq p hp).symm

theorem conjugationSliceMeasure : ConjugationSliceMeasureStatement F A := by
  intro C x U hU htrans μ _ νC _
  obtain ⟨r, hr, hunit, _, hU', B, c, hB, hBo, hc, hsub, hmap⟩ :=
    conjugationSliceMeasureWithin F A C x U hU univ Filter.univ_mem htrans μ νC
  exact ⟨r, hr, hunit, hU', B, c, hB, hBo, hc, hsub, hmap⟩

end Langlands.HarmonicAnalysis.UnitConjugation
