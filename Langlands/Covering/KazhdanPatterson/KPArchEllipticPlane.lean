import Langlands.Covering.KazhdanPatterson.KPArchPowerDensity

/-! # Plane integration for real elliptic orbits -/

noncomputable section
set_option autoImplicit false
open scoped ENNReal
open Real MeasureTheory Set
namespace Langlands.KazhdanPatterson.KPArchRadial

/-- Signed diagonal coordinate in the triangular model of the elliptic quotient. -/
def ellipticShift (u : ℝ) : ℝ := u - u⁻¹

private lemma ellipticShift_image : ellipticShift '' Ioi 0 = univ := by
  refine eq_univ_of_forall fun y => ?_
  have hy : |y| < √(y ^ 2 + 4) := Real.lt_sqrt_of_sq_lt (by rw [sq_abs]; linarith)
  have hs : 0 < (y + √(y ^ 2 + 4)) / 2 := by linarith [neg_le_abs y]
  refine ⟨_, hs, ?_⟩
  unfold ellipticShift
  rw [sub_eq_iff_eq_add, ← sub_eq_iff_eq_add', inv_eq_one_div, eq_div_iff hs.ne']
  nlinarith [Real.sq_sqrt (show 0 ≤ y ^ 2 + 4 by positivity)]

private lemma negInv_pos_image : (fun u : ℝ => -u⁻¹) '' Ioi 0 = Iio 0 := by
  ext x
  constructor
  · rintro ⟨u,(hu : 0 < u),rfl⟩
    exact neg_neg_of_pos (inv_pos.mpr hu)
  · intro (hx : x < 0)
    exact ⟨-x⁻¹, neg_pos.mpr (inv_lt_zero.mpr hx), by simp⟩

private lemma lintegral_ellipticShift (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ u, f (ellipticShift u)) = ∫⁻ y, f y := by
  have hmono : MonotoneOn (fun u : ℝ => -u⁻¹) (Ioi 0) := by
    intro u hu v _ huv
    apply neg_le_neg
    simpa only [one_div] using one_div_le_one_div_of_le hu huv
  have hd (u : ℝ) (hu : u ∈ Ioi (0 : ℝ)) :
      HasDerivAt (fun z : ℝ => -z⁻¹) (u ^ 2)⁻¹ u := by
    simpa only [neg_neg] using! (hasDerivAt_inv (ne_of_gt (show 0 < u from hu))).neg
  have h := lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn measurableSet_Ioi
    (fun u hu => (hd u hu).hasDerivWithinAt) hmono (fun y => f (ellipticShift y))
  rw [negInv_pos_image] at h
  have he (u : ℝ) : ellipticShift (-u⁻¹) = ellipticShift u := by
    simp [ellipticShift, sub_eq_add_neg, add_comm]
  simp only [he] at h
  have hm : MonotoneOn ellipticShift (Ioi 0) := by
    intro u hu v hv huv
    simpa only [ellipticShift, sub_eq_add_neg] using add_le_add huv (hmono hu hv huv)
  have h' := lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn (f := ellipticShift) (f' := fun u => 1 + (u ^ 2)⁻¹)
    measurableSet_Ioi (fun u hu => ((hasDerivAt_id' u).add (hd u hu)).hasDerivWithinAt) hm f
  rw [ellipticShift_image, Measure.restrict_univ] at h'
  have hun : Ioi (0 : ℝ) ∪ Iio 0 = {0}ᶜ := by ext u; simp
  conv => lhs; rw [← restrict_compl_singleton (μ := (volume : Measure ℝ)) 0, ← hun]
  rw [lintegral_union measurableSet_Iio (by simp [Set.disjoint_left]; grind), h]
  simp only [h', ENNReal.ofReal_add zero_le_one
    (inv_nonneg.mpr (sq_nonneg _)), ENNReal.ofReal_one, add_mul, one_mul]
  symm
  apply lintegral_add_left
  exact hf.comp (show Measurable ellipticShift by unfold ellipticShift; fun_prop)

theorem measurePreserving_ellipticShift : MeasurePreserving ellipticShift := by
  have hm : Measurable ellipticShift := by unfold ellipticShift; fun_prop
  refine ⟨hm, ?_⟩
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_map hf hm, lintegral_ellipticShift f hf]

/-- For nonzero first coordinate, half the sum of squared entries of a triangular representative of absolute determinant one. -/
def ellipticHeight (z : ℝ × ℝ) : ℝ := (2 + (ellipticShift z.1 ^ 2 + z.2 ^ 2)) / 2

private def ellipticPlane : ℝ × ℝ → ℂ :=
  Complex.measurableEquivRealProd.symm ∘ Prod.map ellipticShift id

theorem measurable_ellipticHeight : Measurable ellipticHeight := by
  unfold ellipticHeight ellipticShift
  fun_prop

private theorem ellipticPlane_preserving : MeasurePreserving ellipticPlane :=
  Complex.volume_preserving_equiv_real_prod.symm.comp
    (measurePreserving_ellipticShift.prod (MeasurePreserving.id volume))

theorem one_lt_ellipticHeight_ae : ∀ᵐ z : ℝ × ℝ, 1 < ellipticHeight z := by
  have h : ∀ᵐ t : ℝ, t ≠ 0 := by simp [ae_iff]
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae h] with z hz
  unfold ellipticHeight
  nlinarith [sq_nonneg (ellipticShift z.1), sq_pos_of_ne_zero hz]

theorem integral_ellipticHeight {b : ℝ} (hb : 0 < b) (f : ℝ → ℂ) (hf : Measurable f) :
    b • (∫ z : ℝ × ℝ, f (b * ellipticHeight z)) =
      (2 * volume.real (Metric.ball (0 : ℂ) 1)) • ∫ u in Ioi b, f u := by
  have he (z : ℝ × ℝ) : b * ellipticHeight z = (b / 2) * (2 + ‖ellipticPlane z‖ ^ 2) := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    change b * ellipticHeight z = (b / 2) * (2 + (ellipticShift z.1 * ellipticShift z.1 + z.2 * z.2))
    unfold ellipticHeight
    ring
  have hm := ellipticPlane_preserving
  let g := fun z : ℂ => f ((b / 2) * (2 + ‖z‖ ^ 2))
  have hg : Measurable g := hf.comp (by fun_prop)
  simp_rw [he]
  change b • (∫ z, g (ellipticPlane z)) = _
  rw [← integral_map hm.measurable.aemeasurable hg.aestronglyMeasurable, hm.map_eq]
  unfold g
  rw [integral_shift_norm_sq volume Complex.finrank_real_complex (fun u => f (b / 2 * u)) 2,
    integral_comp_mul_left_Ioi f 2 (half_pos hb), div_mul_cancel₀ b (by norm_num : (2 : ℝ) ≠ 0),
    smul_smul, smul_smul]
  congr 1
  field_simp

end Langlands.KazhdanPatterson.KPArchRadial
