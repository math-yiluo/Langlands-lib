import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! # Caps on the complex unit sphere -/

set_option autoImplicit false
set_option quotPrecheck false

noncomputable section

namespace Langlands.Shimura

open MeasureTheory MeasureTheory.Measure Metric Set
open scoped ENNReal Pointwise

variable {r : ℕ}

local notation "E" => EuclideanSpace ℂ (Fin r)
local notation "S" => sphere (0 : E) 1

private def boundaryEuclideanEquiv (m : ℕ) : (Fin m → ℂ) ≃L[ℝ] EuclideanSpace ℂ (Fin m) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m => ℂ)).symm

/-- The unit-sphere measure associated to Lebesgue measure on the
complex coordinate space. -/
def harrisBoundarySphereMeasure (m : ℕ) : Measure (sphere (0 : EuclideanSpace ℂ (Fin m)) 1) :=
  (Measure.map (boundaryEuclideanEquiv m) volume).toSphere

/-- A cap cut out by distance of one complex coordinate from `1`. -/
def harrisBoundarySphereCap (i : Fin r) (d : ℝ) : Set S :=
  {v | ‖(v.val : E) i - 1‖ < d}

theorem isOpen_harrisBoundarySphereCap (i : Fin r) (d : ℝ) :
    IsOpen (harrisBoundarySphereCap i d) :=
  isOpen_lt (((PiLp.continuous_apply 2 _ i).comp continuous_subtype_val).sub continuous_const).norm
    continuous_const

private def capBox (i : Fin r) (d : ℝ) : Set (Fin r → ℂ) :=
  univ.pi fun j => if j = i then ball 1 (2 * d) else ball 0 (Real.sqrt (2 * d))

private theorem mem_capBox_smul {i : Fin r} {d t : ℝ} {v : S}
    (hv : v ∈ harrisBoundarySphereCap i d) (hd : 0 < d) (hd' : d ≤ 1 / 2)
    (ht : 1 - d ≤ t) (ht' : t ≤ 1) :
    (boundaryEuclideanEquiv r).symm (t • v.val) ∈ capBox i d := by
  have ht0 : 0 ≤ t := by linarith
  have hvnorm : ‖v.val‖ = 1 := mem_sphere_zero_iff_norm.mp v.property
  have hsum : ∑ j, ‖(v.val : E) j‖ ^ 2 = 1 := by
    rw [← EuclideanSpace.norm_sq_eq, hvnorm, one_pow]
  have hc : ‖(v.val : E) i - 1‖ < d := hv
  intro j _
  change t • (v.val : E) j ∈ if j = i then ball 1 (2 * d) else ball 0 (Real.sqrt (2 * d))
  by_cases hji : j = i
  · subst j
    simp only [eq_self, ite_true, mem_ball, dist_eq_norm]
    have hsplit : t • (v.val : E) i - 1 =
        t • ((v.val : E) i - 1) + (t - 1) • (1 : ℂ) := by
      rw [smul_sub, sub_smul, one_smul]
      abel
    rw [hsplit]
    refine (norm_add_le _ _).trans_lt ?_
    simp only [norm_smul, Real.norm_of_nonneg ht0, Real.norm_eq_abs, norm_one, mul_one]
    rw [abs_of_nonpos (sub_nonpos.mpr ht')]
    have hp : t * ‖(v.val : E) i - 1‖ < d :=
      (mul_le_of_le_one_left (norm_nonneg _) ht').trans_lt hc
    linarith
  · simp only [hji, ite_false, mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht0]
    refine (mul_le_of_le_one_left (norm_nonneg _) ht').trans_lt ?_
    have hpi : 1 - d < ‖(v.val : E) i‖ := by
      have h := norm_sub_norm_le (1 : ℂ) ((v.val : E) i)
      rw [norm_one, norm_sub_rev] at h
      linarith
    have htwo : ‖(v.val : E) j‖ ^ 2 + ‖(v.val : E) i‖ ^ 2 ≤ 1 := by
      calc
        _ = ∑ k ∈ ({j, i} : Finset (Fin r)), ‖(v.val : E) k‖ ^ 2 := by simp [hji]
        _ ≤ ∑ k, ‖(v.val : E) k‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
        _ = 1 := hsum
    have hjsq : ‖(v.val : E) j‖ ^ 2 < 2 * d := by
      have hpos : 0 < ‖(v.val : E) i‖ + (1 - d) := by linarith
      nlinarith [mul_pos (sub_pos.mpr hpi) hpos, sq_nonneg d]
    exact (Real.lt_sqrt (norm_nonneg _)).mpr hjsq

private theorem volume_capBox (i : Fin r) {d : ℝ} (hd : 0 < d) :
    volume (capBox i d) = ((4 * (NNReal.pi : ℝ≥0∞)) * (2 * (NNReal.pi : ℝ≥0∞)) ^ (r - 1)) *
      (ENNReal.ofReal d) ^ (r + 1) := by
  let a : ℝ≥0∞ := ENNReal.ofReal d
  let f (j : Fin r) := volume (if j = i then ball (1 : ℂ) (2 * d) else ball 0 (Real.sqrt (2 * d)))
  have hi : f i = (4 * (NNReal.pi : ℝ≥0∞)) * a ^ 2 := by
    have hset : (if i = i then ball (1 : ℂ) (2 * d) else ball 0 (Real.sqrt (2 * d))) =
        ball 1 (2 * d) := by simp
    change volume (if i = i then ball (1 : ℂ) (2 * d) else ball 0 (Real.sqrt (2 * d))) = _
    rw [hset, Complex.volume_ball]
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), mul_pow]
    norm_num
    ac_rfl
  have hj (j : Fin r) (hj : j ∈ Finset.univ.erase i) :
      f j = (2 * (NNReal.pi : ℝ≥0∞)) * a := by
    have hset : (if j = i then ball (1 : ℂ) (2 * d) else ball 0 (Real.sqrt (2 * d))) =
        ball 0 (Real.sqrt (2 * d)) := by simp [Finset.ne_of_mem_erase hj]
    change volume (if j = i then ball (1 : ℂ) (2 * d) else ball 0 (Real.sqrt (2 * d))) = _
    rw [hset, Complex.volume_ball, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
      Real.sq_sqrt (by positivity), ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    dsimp [a]
    norm_num
    ac_rfl
  rw [capBox, volume_pi_pi]
  change ∏ j, f j = _
  have hcard : (Finset.univ : Finset (Fin r)).card = r := by simp
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i), hi,
    Finset.prod_congr rfl hj, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i),
    hcard, mul_pow]
  change (4 * (NNReal.pi : ℝ≥0∞) * a ^ 2) * ((2 * (NNReal.pi : ℝ≥0∞)) ^ (r - 1) * a ^ (r - 1)) =
    _ * a ^ (r + 1)
  have hr := Nat.zero_lt_of_lt i.isLt
  have hsum : 2 + (r - 1) = r + 1 := by omega
  rw [← hsum, pow_add]
  ac_rfl

private theorem volumeIoiPow_shell_lower {n : ℕ} (hn : 0 < n) {d : ℝ}
    (hd : 0 < d) (hd' : d ≤ 1 / 2)
    (u : Ioi (0 : ℝ)) (hu : u.val = 1 - d) :
    ENNReal.ofReal (d / n) ≤ volumeIoiPow (n - 1) (Iio ⟨1, mem_Ioi.mpr one_pos⟩ \ Iio u) := by
  have hle : u ≤ (⟨1, mem_Ioi.mpr one_pos⟩ : Ioi (0 : ℝ)) := by
    change u.val ≤ 1
    rw [hu]
    linarith
  have hfin : volumeIoiPow (n - 1) (Iio u) ≠ ⊤ := by rw [volumeIoiPow_apply_Iio]; finiteness
  rw [measure_sdiff (Iio_subset_Iio hle) measurableSet_Iio.nullMeasurableSet hfin,
    volumeIoiPow_apply_Iio, volumeIoiPow_apply_Iio, Nat.sub_add_cancel hn, hu]
  have hn' : (↑(n - 1) : ℝ) + 1 = n := by exact_mod_cast Nat.sub_add_cancel hn
  rw [hn']
  change ENNReal.ofReal (d / n) ≤ ENNReal.ofReal (1 ^ n / n) - ENNReal.ofReal ((1 - d) ^ n / n)
  have h0 : 0 ≤ 1 - d := by linarith
  rw [← ENNReal.ofReal_sub _ (div_nonneg (pow_nonneg h0 _) (Nat.cast_nonneg _)), one_pow]
  apply ENNReal.ofReal_le_ofReal
  have hpow : (1 - d) ^ n ≤ 1 - d := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [pow_succ]
    exact mul_le_of_le_one_left h0 (pow_le_one₀ h0 (by linarith))
  rw [← sub_div]
  exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)

set_option maxHeartbeats 600000 in
/-- The measure of a cap of complex coordinate radius `d` is bounded by
a constant times `d ^ r` for `0 < d ≤ 1/2`. -/
theorem measure_harrisBoundarySphereCap_le (i : Fin r) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ d : ℝ, 0 < d → d ≤ 1 / 2 →
      harrisBoundarySphereMeasure r (harrisBoundarySphereCap i d) ≤
        C * (ENNReal.ofReal d) ^ r := by
  let n := Module.finrank ℝ E
  let C₀ : ℝ≥0∞ := (4 * (NNReal.pi : ℝ≥0∞)) * (2 * (NNReal.pi : ℝ≥0∞)) ^ (r - 1)
  let : Nonempty (Fin r) := ⟨i⟩
  let e := boundaryEuclideanEquiv r
  let μ : Measure E := Measure.map e volume
  let : μ.IsAddHaarMeasure := e.isAddHaarMeasure_map volume
  have hn : 0 < n := Module.finrank_pos
  refine ⟨C₀ * (n : ℝ≥0∞), by dsimp [C₀]; finiteness, ?_⟩
  intro d hd hd'
  let cap := harrisBoundarySphereCap i d
  let u : Ioi (0 : ℝ) := ⟨1 - d, mem_Ioi.mpr (by linarith)⟩
  let T : Set (Ioi (0 : ℝ)) := Iio ⟨1, mem_Ioi.mpr one_pos⟩ \ Iio u
  let a : ℝ≥0∞ := ENNReal.ofReal d
  have hn0 : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast hn.ne'
  have hnf : (n : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hT : MeasurableSet T := measurableSet_Iio.diff measurableSet_Iio
  have hcap : MeasurableSet cap := (isOpen_harrisBoundarySphereCap i d).measurableSet
  have hprod :
      μ.toSphere cap * volumeIoiPow (n - 1) T ≤ volume (capBox i d) := by
    rw [← Measure.prod_prod, ← μ.measurePreserving_homeomorphUnitSphereProd.map_eq,
      (homeomorphUnitSphereProd E).measurableEmbedding.map_apply,
      (MeasurableEmbedding.subtype_coe (measurableSet_singleton (0 : E)).compl).comap_apply]
    change (Measure.map e.toHomeomorph volume)
      (Subtype.val '' (homeomorphUnitSphereProd E ⁻¹' (cap ×ˢ T))) ≤ _
    rw [e.toHomeomorph.measurableEmbedding.map_apply]
    apply measure_mono
    rintro z ⟨y, hy, hyz⟩
    let v := (homeomorphUnitSphereProd E y).1
    let t := (homeomorphUnitSphereProd E y).2
    have hy' : (y : E) = t.val • v.val := by
      rw [← homeomorphUnitSphereProd_symm_apply_coe, Homeomorph.symm_apply_apply]
    have hv : v ∈ cap := hy.1
    have ht : 1 - d ≤ t.val := le_of_not_gt hy.2.2
    have ht' : t.val ≤ 1 := le_of_lt hy.2.1
    have hz : z = e.symm (t.val • v.val) :=
      (e.symm_apply_apply z).symm.trans (congrArg e.symm (hyz.symm.trans hy'))
    rw [hz]
    exact mem_capBox_smul hv hd hd' ht ht'
  have hdiv : a / (n : ℝ≥0∞) = ENNReal.ofReal (d / n) := by
    change ENNReal.ofReal d / (n : ℝ≥0∞) = _
    rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr hn)]
  have hlow : a / (n : ℝ≥0∞) ≤ volumeIoiPow (n - 1) T :=
    hdiv ▸ volumeIoiPow_shell_lower hn hd hd' u rfl
  have h : μ.toSphere cap * (a / (n : ℝ≥0∞)) ≤ C₀ * a ^ (r + 1) :=
    (show μ.toSphere cap * (a / (n : ℝ≥0∞)) ≤ μ.toSphere cap * volumeIoiPow (n - 1) T by
      gcongr).trans (hprod.trans_eq (volume_capBox i hd))
  have hdiv0 : a / (n : ℝ≥0∞) ≠ 0 := by
    rw [hdiv]
    exact (ENNReal.ofReal_pos.mpr (div_pos hd (Nat.cast_pos.mpr hn))).ne'
  have hdivf : a / (n : ℝ≥0∞) ≠ ⊤ := hdiv.trans_ne ENNReal.ofReal_ne_top
  apply (ENNReal.mul_le_mul_iff_left hdiv0 hdivf).mp
  refine h.trans_eq ?_
  change C₀ * a ^ (r + 1) = (C₀ * (n : ℝ≥0∞) * a ^ r) * (a / (n : ℝ≥0∞))
  symm
  rw [ENNReal.div_eq_inv_mul, pow_succ]
  calc
    _ = C₀ * ((n : ℝ≥0∞) * (n : ℝ≥0∞)⁻¹) * (a ^ r * a) := by ac_rfl
    _ = _ := by rw [ENNReal.mul_inv_cancel hn0 hnf, mul_one]

end Langlands.Shimura
