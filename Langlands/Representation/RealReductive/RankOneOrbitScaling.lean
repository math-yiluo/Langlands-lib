import Langlands.Shimura.PEL.HarrisShelstadRankOneOrbitalLimit

/-! # The unit orbits and dilation of the indefinite rank-one fiber measures -/

noncomputable section

open MeasureTheory Set Langlands.Shimura.KottwitzReal
open scoped ENNReal Real

set_option autoImplicit false

namespace Langlands.RealReductive

local notation "E" => ℝ × ℂ

private theorem measurable_fiberPoint (s : ℝ) :
    Measurable (rankOneFiberPoint (-1) s) :=
  ((continuous_rankOneFiberPoint (-1)).comp (continuous_const.prodMk continuous_id)).measurable

private def polarDomain (s : ℝ) : Set (ℝ × ℝ) :=
  {x : ℝ | 0 < (-1 : ℝ) * (s - x ^ 2)} ×ˢ Ioo (-π) π

private theorem measurableSet_polarDomain (s : ℝ) : MeasurableSet (polarDomain s) :=
  (measurableSet_lt measurable_const (by fun_prop)).prod measurableSet_Ioo

private theorem fiber_mass_ne_zero (s : ℝ) (hs : s ≤ 1) (O : Set E) (hc : IsClosed O)
    (hO : ∀ z : E, rankOneQuadraticForm (-1) z = s → 2 < z.1 → z ∈ O) :
    rankOneFiberMeasure (-1) s O ≠ 0 := by
  rw [rankOneFiberMeasure, Measure.smul_apply,
    Measure.map_apply (measurable_fiberPoint s) hc.measurableSet,
    Measure.restrict_apply (measurable_fiberPoint s hc.measurableSet)]
  apply mul_ne_zero (by simp : (2 : ℝ≥0∞)⁻¹ ≠ 0)
  have hpos : 0 < volume (Ioi (2 : ℝ) ×ˢ Ioo (-π) π) :=
    (isOpen_Ioi.prod isOpen_Ioo).measure_pos volume
      ⟨(3, 0), by norm_num [Real.pi_pos]⟩
  refine (hpos.trans_le (measure_mono ?_)).ne'
  intro p hp
  have h2 : 2 < p.1 := hp.1
  have hx : 0 < (-1 : ℝ) * (s - p.1 ^ 2) := by nlinarith
  exact ⟨hO _ (rankOneQuadraticForm_fiberPoint _ _ _ (by norm_num) hx.le) h2, hx, hp.2⟩

/-- The two unit orbits are closed and have nonzero discriminant fiber mass. -/
theorem rankOneUnitMass (p : E) (hp : p = (1, 0) ∨ p = (0, 1)) :
    IsClosed (rankOneOrbit 1 p) ∧
      rankOneFiberMeasure (-1) (rankOneQuadraticForm (-1) p) (rankOneOrbit 1 p) ≠ 0 := by
  rcases hp with rfl | rfl
  · have hc := harrisShelstadRankOneClosedOrbits.1 1 one_ne_zero
    refine ⟨hc, fiber_mass_ne_zero _ (by norm_num [rankOneQuadraticForm]) _ hc ?_⟩
    rw [rankOneOrbit_elliptic one_ne_zero]
    intro z hz hx
    exact ⟨by simpa [rankOneQuadraticForm] using hz, by rw [div_one]; linarith⟩
  · have hc := harrisShelstadRankOneClosedOrbits.2.1 1 one_pos
    rw [Complex.ofReal_one] at hc
    refine ⟨hc, fiber_mass_ne_zero _ (by norm_num [rankOneQuadraticForm]) _ hc ?_⟩
    have he := rankOneOrbit_split (t := 1) one_pos
    rw [Complex.ofReal_one] at he
    rw [he]
    intro z hz _
    simpa [rankOneQuadraticForm] using hz

private theorem map_axial (s a : ℝ) (ha : 0 < a) :
    Measure.map (Prod.map (a * ·) id) (volume.restrict (polarDomain s)) =
      ENNReal.ofReal a⁻¹ • volume.restrict (polarDomain (a ^ 2 * s)) := by
  have hpre : Prod.map (a * ·) id ⁻¹' polarDomain (a ^ 2 * s) = polarDomain s := by
    ext p
    change (0 < -1 * (a ^ 2 * s - (a * p.1) ^ 2) ∧ p.2 ∈ Ioo (-π) π) ↔
      (0 < -1 * (s - p.1 ^ 2) ∧ p.2 ∈ Ioo (-π) π)
    rw [mul_pow, ← mul_sub, mul_left_comm, mul_pos_iff_of_pos_left (pow_pos ha 2)]
  have hmap : Measure.map (Prod.map (a * ·) id) (volume : Measure (ℝ × ℝ)) =
      ENNReal.ofReal a⁻¹ • volume := by
    change Measure.map (Prod.map (a * ·) id) ((volume : Measure ℝ).prod volume) =
      ENNReal.ofReal a⁻¹ • ((volume : Measure ℝ).prod volume)
    rw [← Measure.map_prod_map _ _ (measurable_const_mul _) measurable_id,
      Real.map_volume_mul_left ha.ne', abs_of_pos (inv_pos.mpr ha), Measure.map_id,
      Measure.prod_smul_left]
  rw [← hpre, ← Measure.restrict_map (by fun_prop) (measurableSet_polarDomain _),
    hmap, Measure.restrict_smul]

private theorem map_pos_fiber (s a : ℝ) (ha : 0 < a) :
    Measure.map (fun v : E => a • v) (rankOneFiberMeasure (-1) s) =
      ENNReal.ofReal a⁻¹ • rankOneFiberMeasure (-1) (a ^ 2 * s) := by
  have heq : (fun v : E => a • v) ∘ rankOneFiberPoint (-1) s =
      rankOneFiberPoint (-1) (a ^ 2 * s) ∘ Prod.map (a * ·) id := by
    funext p
    apply Prod.ext
    · rfl
    · change a • Complex.polarCoord.symm (Real.sqrt (-1 * (s - p.1 ^ 2)), p.2) =
        Complex.polarCoord.symm (Real.sqrt (-1 * (a ^ 2 * s - (a * p.1) ^ 2)), p.2)
      simp only [Complex.polarCoord_symm_apply, Complex.real_smul]
      rw [mul_pow, ← mul_sub, mul_left_comm (-1 : ℝ), Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq ha.le, Complex.ofReal_mul, mul_assoc]
  change Measure.map _ ((2 : ℝ≥0∞)⁻¹ • Measure.map _ (volume.restrict (polarDomain s))) = _
  rw [Measure.map_smul _ (by fun_prop), Measure.map_map (by fun_prop) (measurable_fiberPoint s), heq,
    ← Measure.map_map (measurable_fiberPoint _) (by fun_prop), map_axial s a ha,
    Measure.map_smul _ (measurable_fiberPoint _).aemeasurable, smul_comm]
  rfl

private theorem map_fiber (s t : ℝ) (ht : t ≠ 0) :
    Measure.map (fun v : E => t • v) (rankOneFiberMeasure (-1) s) =
      ENNReal.ofReal |t|⁻¹ • rankOneFiberMeasure (-1) (t ^ 2 * s) := by
  rcases lt_or_gt_of_ne ht with h | h
  · have hvol : MeasurePreserving (Homeomorph.neg E) volume volume := by
      let : Measure.IsAddHaarMeasure (volume : Measure E) := by
        change Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod (volume : Measure ℂ))
        infer_instance
      exact Measure.measurePreserving_neg volume
    have hinv := harrisShelstadRankOneFiberInvariance (-1) (by norm_num) (Homeomorph.neg E)
      hvol (fun z => by simp [rankOneQuadraticForm]) s
    have heq : (fun v : E => t • v) = (fun v : E => (-t) • v) ∘ (Homeomorph.neg E) := by
      funext v
      simp
    rw [heq, ← Measure.map_map (by fun_prop) (Homeomorph.neg E).continuous.measurable,
      hinv.map_eq, map_pos_fiber s _ (neg_pos.mpr h), neg_sq, abs_of_neg h]
  · rw [abs_of_pos h, map_pos_fiber s _ h]

private theorem quadratic_smul (t : ℝ) (v : E) :
    rankOneQuadraticForm (-1) (t • v) = t ^ 2 * rankOneQuadraticForm (-1) v := by
  change (t * v.1) ^ 2 + -1 * Complex.normSq (t • v.2) = _
  simp only [rankOneQuadraticForm, Complex.real_smul, map_mul, Complex.normSq_ofReal]
  ring

private theorem dilation_data (p : E) (hp : p = (1, 0) ∨ p = (0, 1)) (t : ℝ) (ht : t ≠ 0) :
    let y : E := (t * p.1, |t| • p.2)
    IsClosed (rankOneOrbit 1 y) ∧
      rankOneQuadraticForm (-1) y = t ^ 2 * rankOneQuadraticForm (-1) p ∧
      Real.sqrt |rankOneQuadraticForm (-1) y| = |t| ∧
      (fun v : E => t • v) ⁻¹' rankOneOrbit 1 y = rankOneOrbit 1 p := by
  have ht2 := pow_ne_zero 2 ht
  rcases hp with rfl | rfl
  · dsimp only
    rw [mul_one, smul_zero]
    have he : rankOneQuadraticForm (-1) (t, 0) = t ^ 2 := by simp [rankOneQuadraticForm]
    refine ⟨harrisShelstadRankOneClosedOrbits.1 t ht, by simp [rankOneQuadraticForm],
      by rw [he, abs_of_nonneg (sq_nonneg _), Real.sqrt_sq_eq_abs], ?_⟩
    rw [rankOneOrbit_elliptic ht, rankOneOrbit_elliptic one_ne_zero]
    ext v
    simp only [mem_preimage, mem_ofPred_eq, quadratic_smul, show (t • v).1 = t * v.1 from rfl,
      mul_div_cancel_left₀ _ ht, div_one, one_pow, mul_eq_left₀ ht2]
  · dsimp only
    rw [mul_zero, Complex.real_smul, mul_one]
    have he : rankOneQuadraticForm (-1) (0, (|t| : ℝ)) = -(t ^ 2) := by
      simp [rankOneQuadraticForm, Complex.normSq_ofReal, ← pow_two]
    refine ⟨harrisShelstadRankOneClosedOrbits.2.1 _ (abs_pos.mpr ht),
      by rw [he]; simp [rankOneQuadraticForm],
      by rw [he, abs_neg, abs_of_nonneg (sq_nonneg _), Real.sqrt_sq_eq_abs], ?_⟩
    have hs := rankOneOrbit_split (t := 1) one_pos
    rw [Complex.ofReal_one] at hs
    rw [rankOneOrbit_split (abs_pos.mpr ht), sq_abs, hs]
    ext v
    simp only [mem_preimage, mem_ofPred_eq, quadratic_smul, one_pow]
    rw [← mul_neg_one (t ^ 2), mul_right_inj' ht2]

/-- The factor in the normalized orbital integral cancels the scaling of the
fiber measure for either sign of the real parameter. -/
theorem rankOneOrbitScaling (p : E) (hp : p = (1, 0) ∨ p = (0, 1))
    (φ : E → ℂ) (hφ : Continuous φ) (t : ℝ) (ht : t ≠ 0) :
    (∫ v in rankOneOrbit 1 p, φ (t • v) ∂rankOneFiberMeasure (-1) (rankOneQuadraticForm (-1) p)) =
      rankOneNormalizedOrbitIntegral 1 (t * p.1, |t| • p.2) φ := by
  obtain ⟨hc, hq, hn, hpre⟩ := dilation_data p hp t ht
  have hm : Measurable (fun v : E => t • v) := by fun_prop
  have hsign : rankOneSignatureSign 1 = -1 := rfl
  rw [← integral_map hm.aemeasurable hφ.measurable.aestronglyMeasurable,
    ← hpre, ← Measure.restrict_map hm hc.measurableSet, map_fiber _ _ ht,
    Measure.restrict_smul, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (abs_nonneg _)), rankOneNormalizedOrbitIntegral,
    hsign, hn, hq]

end Langlands.RealReductive
