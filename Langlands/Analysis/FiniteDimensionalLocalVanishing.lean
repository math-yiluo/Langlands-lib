import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.OpenPos

/-! # Local small values in finite-dimensional families -/

noncomputable section
set_option autoImplicit false
open Filter Set Topology Metric
namespace Langlands.Analysis

variable {X ι : Type*} [TopologicalSpace X] {l : Filter ι}

/-- Every nonempty open set contains an arbitrarily small value of each
sufficiently late function. The point may vary with the function. -/
def HasLocalSmallValues (F : ι → X → ℂ) (l : Filter ι) : Prop :=
  ∀ U : Set X, IsOpen U → U.Nonempty → ∀ ε : ℝ, 0 < ε → ∀ᶠ n in l, ∃ x ∈ U, ‖F n x‖ < ε

private theorem tendsto_coordinates {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] (T : E →ₗ[ℂ] (X → ℂ)) (hi : Function.Injective T)
    (hc : Continuous (fun p : E × X => T p.1 p.2)) {v : ι → E}
    (h : HasLocalSmallValues (fun n => T (v n)) l) : Tendsto v l (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let w := fun n => ((‖v n‖ : ℂ)⁻¹) • v n
  let P := fun s : Set E => ∀ᶠ n in l, w n ∈ s → ‖v n‖ < ε
  let := FiniteDimensional.proper ℂ E
  have hp : P (sphere 0 1) := by
    refine (isCompact_sphere (0 : E) 1).induction_on (p := P) ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun n hn => (notMem_empty _ hn).elim
    · intro s t hst ht
      exact ht.mono fun _ hn hw => hn (hst hw)
    · intro s t hs ht
      exact (hs.and ht).mono fun _ hn hw => hw.elim hn.1 hn.2
    intro y hy
    have hne : T y ≠ 0 := by
      rw [← map_zero T, ne_eq, hi.eq_iff]
      exact ne_of_mem_of_not_mem hy (by simp)
    obtain ⟨x,hx⟩ := Function.ne_iff.mp hne
    obtain ⟨δ,hδ,hx'⟩ := exists_between (norm_pos_iff.mpr (show T y x ≠ 0 from hx))
    have hprod := (isOpen_lt (continuous_const (y := δ)) hc.norm).mem_nhds
      (show (y,x) ∈ {p : E × X | δ < ‖T p.1 p.2‖} from hx')
    obtain ⟨s,hs,U,hU,hsU⟩ := mem_nhds_prod_iff.mp hprod
    refine ⟨s,mem_nhdsWithin_of_mem_nhds hs,?_⟩
    filter_upwards [h (interior U) isOpen_interior ⟨x,mem_interior_iff_mem_nhds.mpr hU⟩
      (ε*δ) (by positivity)] with n hn hw
    obtain ⟨z,hz,hz'⟩ := hn
    have hδ' : δ < ‖T (w n) z‖ := hsU (show (w n,z) ∈ s ×ˢ U from ⟨hw,interior_subset hz⟩)
    simp only [w,map_smul,Pi.smul_apply,norm_smul,norm_inv,Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg _)] at hδ'
    by_contra! hle
    have hp := hε.trans_le hle
    exact (not_lt_of_ge ((mul_le_mul_of_nonneg_right hle hδ.le).trans
      ((lt_inv_mul_iff₀ hp).mp hδ').le)) hz'
  filter_upwards [hp] with n hn
  rw [dist_zero_right]
  by_cases hv : v n = 0
  · simpa [hv] using hε
  · apply hn
    simp only [mem_sphere,dist_zero_right,w,norm_smul,norm_inv,Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg _),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

/-- In a finite-dimensional span of continuous functions, local small values
imply uniform convergence to zero on every compact set. -/
theorem HasLocalSmallValues.tendstoUniformlyOn {F : ι → X → ℂ}
    (h : HasLocalSmallValues F l) (hc : ∀ n, Continuous (F n))
    (hd : FiniteDimensional ℂ (Submodule.span ℂ (range F)))
    {K : Set X} (hK : IsCompact K) : TendstoUniformlyOn F 0 l K := by
  classical
  let V := Submodule.span ℂ (range F)
  let b := Module.finBasis ℂ V
  let T : (Fin (Module.finrank ℂ V) → ℂ) →ₗ[ℂ] (X → ℂ) := V.subtype.comp b.equivFun.symm.toLinearMap
  let v : ι → (Fin (Module.finrank ℂ V) → ℂ) := fun n => b.equivFun ⟨F n, Submodule.subset_span (mem_range_self n)⟩
  have he (n : ι) : T (v n) = F n := by
    simp only [T,v,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply,Submodule.subtype_apply]
  have hi : Function.Injective T := V.subtype_injective.comp b.equivFun.symm.injective
  have hb (f : V) : Continuous f.val := by
    refine Submodule.span_induction (p := fun g _ => Continuous g) ?_ continuous_zero ?_ ?_ f.property
    · rintro _ ⟨n,rfl⟩
      exact hc n
    · exact fun _ _ _ _ ha hb => ha.add hb
    · exact fun _ _ _ ha => continuous_const.smul ha
  have ht : Continuous (fun p : (Fin (Module.finrank ℂ V) → ℂ) × X => T p.1 p.2) := by
    simp only [T,LinearMap.comp_apply,LinearEquiv.coe_coe,Module.Basis.equivFun_symm_apply,
      map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,Submodule.subtype_apply]
    exact continuous_finsetSum _ fun i _ => ((continuous_apply i).comp continuous_fst).smul
      ((hb (b i)).comp continuous_snd)
  have hv := tendsto_coordinates T hi ht (v := v) (by simpa only [he] using h)
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have hu : ∀ᶠ y in 𝓝 (0 : (Fin (Module.finrank ℂ V) → ℂ)), ∀ x ∈ K, ‖T y x‖ < ε := by
    apply hK.eventually_forall_of_forall_eventually
    intro x _
    exact (isOpen_lt ht.norm continuous_const).mem_nhds (by simp [hε])
  simpa only [he, Pi.zero_apply, dist_zero_left] using hv.eventually hu

/-- A perturbation tending to zero uniformly on compact sets preserves local small values. -/
theorem HasLocalSmallValues.perturb [LocallyCompactSpace X] {F G : ι → X → ℂ}
    (h : HasLocalSmallValues F l)
    (he : ∀ K : Set X, IsCompact K → TendstoUniformlyOn (F - G) 0 l K) :
    HasLocalSmallValues G l := by
  rintro U hU ⟨x,hx⟩ ε hε
  obtain ⟨K,hK,hxK,hKU⟩ := exists_compact_subset hU hx
  filter_upwards [h _ isOpen_interior ⟨x,hxK⟩ _ (half_pos hε),
    Metric.tendstoUniformlyOn_iff.mp (he K hK) _ (half_pos hε)] with n hn he'
  obtain ⟨y,hy,hfy⟩ := hn
  have hdiff : ‖F n y - G n y‖ < ε / 2 := by
    simpa only [Pi.zero_apply, Pi.sub_apply, dist_zero_left] using he' y (interior_subset hy)
  refine ⟨y,hKU (interior_subset hy),?_⟩
  calc
    ‖G n y‖ = ‖F n y - (F n y - G n y)‖ := by rw [sub_sub_cancel]
    _ ≤ _ := norm_sub_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hfy hdiff
    _ = ε := add_halves ε

open MeasureTheory
open scoped ENNReal

/-- If squared norms descend along an open map, vanishing of their integrals on
compact sets of the base supplies local small values upstairs. -/
theorem HasLocalSmallValues.of_integral {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    [LocallyCompactSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    (μ : Measure Y) [Measure.IsOpenPosMeasure μ] {p : X → Y} (hp : IsOpenMap p)
    {F : ι → X → ℂ} (D : ι → Y → ℝ≥0∞)
    (hd : ∀ n x, ENNReal.ofReal (‖F n x‖ ^ 2) = D n (p x))
    (ht : ∀ K : Set Y, IsCompact K → Tendsto (fun n => ∫⁻ y in K, D n y ∂μ) l (𝓝 0)) :
    HasLocalSmallValues F l := by
  rintro U hU ⟨x,hx⟩ ε hε
  obtain ⟨K,hK,hxK,hKU⟩ := exists_compact_subset (hp U hU) (mem_image_of_mem p hx)
  have hpos : 0 < ENNReal.ofReal (ε ^ 2) * μ K :=
    pos_iff_ne_zero.mpr (mul_ne_zero (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hε)).ne'
      (Measure.measure_pos_of_nonempty_interior μ ⟨_,hxK⟩).ne')
  filter_upwards [(ht K hK).eventually (gt_mem_nhds hpos)] with n hn
  by_contra! h
  apply (not_le.mpr hn)
  rw [← setLIntegral_const]
  apply setLIntegral_mono' hK.measurableSet
  intro y hy
  obtain ⟨z,hz,rfl⟩ := hKU hy
  rw [← hd]
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hε.le (h z hz) _)

end Langlands.Analysis
