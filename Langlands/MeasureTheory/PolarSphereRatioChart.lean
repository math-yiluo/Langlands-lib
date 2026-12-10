import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Ratio coordinates for polar sphere measure

In a linear volume splitting into one scalar and the remaining coordinates,
the unit sphere has a hemisphere parametrized by the ratios to the scalar
coordinate. Slicing the truncated cone proves the density in these coordinates.
-/

open MeasureTheory Metric Set
open scoped Pointwise

namespace Langlands

noncomputable section

set_option autoImplicit false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {d : ℕ}

local notation "X" => (Fin d → ℝ)
local notation "P" => (ℝ × X)
local notation "S" => sphere (0 : E) 1

variable (e : E ≃L[ℝ] (ℝ × (Fin d → ℝ)))

/-- The scalar coordinate of the unit vector with ratios `u`. -/
def polarSphereRatioRadius (u : X) : ℝ := ‖e.symm (1, u)‖⁻¹

theorem polarSphereRatioRadius_pos (u : X) : 0 < polarSphereRatioRadius e u := by
  have h : e.symm (1, u) ≠ 0 := by
    rw [← map_zero e.symm, e.symm.injective.ne_iff]
    exact fun h => one_ne_zero (congrArg Prod.fst h)
  exact inv_pos.mpr (norm_pos_iff.mpr h)

/-- Normalize the vector with scalar coordinate one. -/
def polarSphereRatioSection (u : X) : S :=
  ⟨polarSphereRatioRadius e u • e.symm (1, u), by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (polarSphereRatioRadius_pos e u).le]
    exact inv_mul_cancel₀ (mt inv_eq_zero.mpr (polarSphereRatioRadius_pos e u).ne')⟩

/-- Divide the other coordinates by the scalar coordinate. -/
def polarSphereRatioCoordinates (v : E) : X := (e v).1⁻¹ • (e v).2

theorem polarSphereRatioSection_split (u : X) :
    e (polarSphereRatioSection e u).val =
      (polarSphereRatioRadius e u, polarSphereRatioRadius e u • u) := by
  change e (polarSphereRatioRadius e u • e.symm (1, u)) = _
  rw [map_smul, e.apply_symm_apply]
  exact Prod.ext (mul_one _) rfl

@[simp]
theorem polarSphereRatioCoordinates_section (u : X) :
    polarSphereRatioCoordinates e (polarSphereRatioSection e u).val = u := by
  rw [polarSphereRatioCoordinates, polarSphereRatioSection_split]
  exact inv_smul_smul₀ (polarSphereRatioRadius_pos e u).ne' u

theorem polarSphereRatioSection_coordinates (v : S) (hv : 0 < (e v.val).1) :
    polarSphereRatioSection e (polarSphereRatioCoordinates e v.val) = v := by
  let t := (e v.val).1
  let u := polarSphereRatioCoordinates e v.val
  have he : e.symm (1, u) = t⁻¹ • v.val := by
    apply e.injective
    rw [e.apply_symm_apply, map_smul]
    exact Prod.ext (inv_mul_cancel₀ hv.ne').symm rfl
  apply Subtype.ext
  have hn : ‖e.symm (1, u)‖ = t⁻¹ := by
    rw [he, norm_smul, mem_sphere_zero_iff_norm.mp v.property, mul_one,
      Real.norm_of_nonneg (inv_nonneg.mpr hv.le)]
  change polarSphereRatioRadius e u • e.symm (1, u) = v.val
  rw [polarSphereRatioRadius, hn, inv_inv, he, smul_inv_smul₀ hv.ne']

theorem polarSphereRatioSection_image (A : Set X) :
    polarSphereRatioSection e '' A =
      {v : S | 0 < (e v.val).1 ∧ polarSphereRatioCoordinates e v.val ∈ A} := by
  ext v
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨by rw [polarSphereRatioSection_split]; exact polarSphereRatioRadius_pos e u,
      by rwa [polarSphereRatioCoordinates_section]⟩
  · rintro ⟨hv, hu⟩
    exact ⟨_, hu, polarSphereRatioSection_coordinates e v hv⟩

variable [MeasurableSpace E] [BorelSpace E]

theorem measurableSet_polarSphereRatioSection_image {A : Set X} (hA : MeasurableSet A) :
    MeasurableSet (polarSphereRatioSection e '' A) := by
  rw [polarSphereRatioSection_image]
  exact (measurableSet_lt measurable_const (by fun_prop :
    Measurable (fun v : S => (e v.val).1))).inter
      ((by unfold polarSphereRatioCoordinates; fun_prop :
        Measurable (fun v : S => polarSphereRatioCoordinates e v.val)) hA)

private def ratioCone (A : Set X) : Set P :=
  {p | p.1 ∈ Ioo 0 (polarSphereRatioRadius e (p.1⁻¹ • p.2)) ∧ p.1⁻¹ • p.2 ∈ A}

private theorem measurable_polarRatioRadius : Measurable (polarSphereRatioRadius e) :=
  (by unfold polarSphereRatioRadius; fun_prop)

private theorem measurableSet_ratioCone {A : Set X} (hA : MeasurableSet A) :
    MeasurableSet (ratioCone e A) := by
  have h : Measurable (fun p : P => p.1⁻¹ • p.2) := by fun_prop
  exact ((measurableSet_lt measurable_const measurable_fst).inter
    (measurableSet_lt measurable_fst ((measurable_polarRatioRadius e).comp h))).inter (h hA)

omit [MeasurableSpace E] [BorelSpace E] in
private theorem cone_eq_preimage_ratioCone (A : Set X) :
    Ioo (0 : ℝ) 1 • (Subtype.val '' (polarSphereRatioSection e '' A)) =
      e ⁻¹' ratioCone e A := by
  ext x
  constructor
  · rintro ⟨r, hr, _, ⟨_, ⟨u, hu, rfl⟩, rfl⟩, rfl⟩
    have hpos := polarSphereRatioRadius_pos e u
    have ht := mul_pos hr.1 hpos
    have hlt : r * polarSphereRatioRadius e u < polarSphereRatioRadius e u := by
      simpa only [one_mul] using mul_lt_mul_of_pos_right hr.2 hpos
    rw [mem_preimage, map_smul, polarSphereRatioSection_split]
    let t := r * polarSphereRatioRadius e u
    change t ∈ Ioo 0 (polarSphereRatioRadius e (t⁻¹ • (r • (polarSphereRatioRadius e u • u)))) ∧
      t⁻¹ • (r • (polarSphereRatioRadius e u • u)) ∈ A
    rw [smul_smul r (polarSphereRatioRadius e u), inv_smul_smul₀ ht.ne']
    exact ⟨⟨ht, hlt⟩, hu⟩
  · intro hx
    let t := (e x).1
    let u : X := t⁻¹ • (e x).2
    change t ∈ Ioo 0 (polarSphereRatioRadius e u) ∧ u ∈ A at hx
    have hpos := polarSphereRatioRadius_pos e u
    refine ⟨t / polarSphereRatioRadius e u, ⟨div_pos hx.1.1 hpos, (div_lt_one hpos).mpr hx.1.2⟩,
      (polarSphereRatioSection e u).val, ⟨_, ⟨u, hx.2, rfl⟩, rfl⟩, ?_⟩
    apply e.injective
    rw [map_smul, polarSphereRatioSection_split]
    refine Prod.ext (div_mul_cancel₀ _ hpos.ne') ?_
    change (t / polarSphereRatioRadius e u) • (polarSphereRatioRadius e u • u) = (e x).2
    rw [smul_smul, div_mul_cancel₀ _ hpos.ne', smul_inv_smul₀ hx.1.1.ne']

private def ratioDomain (A : Set X) : Set P :=
  {p | p.1 ∈ Ioo 0 (polarSphereRatioRadius e p.2) ∧ p.2 ∈ A}

private theorem measurableSet_ratioDomain {A : Set X} (hA : MeasurableSet A) :
    MeasurableSet (ratioDomain e A) :=
  ((measurableSet_lt measurable_const measurable_fst).inter
    (measurableSet_lt measurable_fst ((measurable_polarRatioRadius e).comp measurable_snd))).inter
      (measurable_snd hA)

omit [MeasurableSpace E] [BorelSpace E] in
private theorem ratioCone_slice (A : Set X) {t : ℝ} (ht : 0 < t) :
    Prod.mk t ⁻¹' ratioCone e A = t • (Prod.mk t ⁻¹' ratioDomain e A) := by
  ext x
  constructor
  · intro hx
    exact ⟨t⁻¹ • x, hx, smul_inv_smul₀ ht.ne' x⟩
  · rintro ⟨u, hu, rfl⟩
    change t ∈ Ioo 0 (polarSphereRatioRadius e (t⁻¹ • (t • u))) ∧ t⁻¹ • (t • u) ∈ A
    rwa [inv_smul_smul₀ ht.ne']

private def ratioRayMeasure (d : ℕ) : Measure ℝ :=
  volume.withDensity fun t => ENNReal.ofReal (t ^ d)

private theorem volume_ratioCone {A : Set X} (hA : MeasurableSet A) :
    volume (ratioCone e A) = (ratioRayMeasure d).prod volume (ratioDomain e A) := by
  change (volume.prod volume) (ratioCone e A) = _
  rw [Measure.prod_apply (measurableSet_ratioCone e hA), Measure.prod_apply
    (measurableSet_ratioDomain e hA), ratioRayMeasure,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop)
      (measurable_measure_prodMk_left (measurableSet_ratioDomain e hA))]
  apply lintegral_congr
  intro t
  by_cases ht : 0 < t
  · rw [ratioCone_slice e A ht, Measure.addHaar_smul_of_nonneg _ ht.le,
      Module.finrank_pi, Fintype.card_fin, Pi.mul_apply, ENNReal.ofReal_pow ht.le]
  · have hC : Prod.mk t ⁻¹' ratioCone e A = ∅ := by
      ext x
      exact iff_false_intro fun hx => ht hx.1.1
    have hD : Prod.mk t ⁻¹' ratioDomain e A = ∅ := by
      ext x
      exact iff_false_intro fun hx => ht hx.1.1
    simp [hC, hD]

private theorem ratioRayMeasure_Ioo {r : ℝ} (hr : 0 < r) :
    ratioRayMeasure d (Ioo 0 r) = ENNReal.ofReal (r ^ (d + 1) / (d + 1)) := by
  rw [ratioRayMeasure, withDensity_apply _ measurableSet_Ioo,
    Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    ← ofReal_integral_eq_lintegral_ofReal (intervalIntegral.intervalIntegrable_pow _).1,
    ← intervalIntegral.integral_of_le hr.le]
  · simp
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact pow_nonneg ht.1.le _

/-- In the ratio chart the sphere measure has density
\(\|e^{-1}(1,u)\|^{-d-1}\) against coordinate Lebesgue measure. -/
theorem polarSphereRatioSection_volume {μ : Measure E} (he : MeasurePreserving e μ volume)
    {A : Set X} (hA : MeasurableSet A) :
    μ.toSphere (polarSphereRatioSection e '' A) =
      ∫⁻ u in A, ENNReal.ofReal ((polarSphereRatioRadius e u) ^ (d + 1)) := by
  have hdim : Module.finrank ℝ E = d + 1 := by
    rw [e.toLinearEquiv.finrank_eq, Module.finrank_prod, Module.finrank_self,
      Module.finrank_pi, Fintype.card_fin, Nat.add_comm]
  rw [Measure.toSphere_apply' _ (measurableSet_polarSphereRatioSection_image e hA), hdim,
    cone_eq_preimage_ratioCone, he.measure_preimage (measurableSet_ratioCone e hA).nullMeasurableSet,
    volume_ratioCone e hA]
  have : SFinite (ratioRayMeasure d) := by unfold ratioRayMeasure; infer_instance
  rw [Measure.prod_apply_symm (measurableSet_ratioDomain e hA)]
  classical
  have hslice (u : X) : (fun t : ℝ => (t, u)) ⁻¹' ratioDomain e A =
      if u ∈ A then Ioo 0 (polarSphereRatioRadius e u) else ∅ := by
    ext t
    by_cases h : u ∈ A <;> simp [ratioDomain, h]
  simp_rw [hslice, apply_ite (ratioRayMeasure d), measure_empty,
    ratioRayMeasure_Ioo (polarSphereRatioRadius_pos e _)]
  rw [← lintegral_indicator hA, ← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top (d + 1))]
  apply lintegral_congr
  intro u
  by_cases hu : u ∈ A
  · simp only [hu, ite_true, indicator_of_mem]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    congr 1
    have hn : (0 : ℝ) < d + 1 := by positivity
    push_cast
    field_simp
  · simp [hu]

end

end Langlands
