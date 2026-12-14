import Langlands.Covering.KazhdanPatterson.KPRankTwoNonsplitChart
import Langlands.BaseChange.WeylHaarScaling

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson.Nonsplit
open MeasureTheory Filter QuotientIntegration BaseChange HarmonicAnalysis
open scoped _root_.Topology
attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
local notation "P" => F × Fˣ
local notation "GL" => GeneralLinear 2 F

theorem window {X : Type} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [TotallyDisconnectedSpace X] {x : X} {U : Set X} (hu : U ∈ 𝓝 x) :
    ∃ V : Set X, IsClopen V ∧ IsCompact V ∧ x ∈ V ∧ V ⊆ U := by
  obtain ⟨K,hc,hK⟩ := exists_compact_mem_nhds x
  obtain ⟨V,⟨hv,hx⟩,h⟩ := (nhds_basis_isClopen x).mem_iff.mp (inter_mem hK hu)
  exact ⟨V,hv,hc.of_isClosed_subset hv.isClosed (fun _ hy => (h hy).1),hx,fun _ hy => (h hy).2⟩

section Average
variable [MeasurableSpace F] [BorelSpace F] [MeasurableSpace Fˣ] [BorelSpace Fˣ]
  [SecondCountableTopology F] [SecondCountableTopology Fˣ]

private theorem average (μ : Measure (P)) [IsFiniteMeasureOnCompacts μ]
    (hi : ∀ (w : F) (f : P → ℂ), (∫ z, f (z.1+w,z.2) ∂μ) = ∫ z, f z ∂μ)
    (m : Measure F) [m.IsAddHaarMeasure] (k : F → ℂ) (hk : Continuous k) (hc : HasCompactSupport k)
    (f : P → ℂ) (hf : Continuous f) (hs : HasCompactSupport f) :
    (∫ z, f z ∂μ) * (∫ t, k t ∂m) = ∫ z, (∫ t, f (t,z.2) ∂m) * k z.1 ∂μ := by
  let g (z : P) (w : F) := f z * k (z.1 + w)
  have ig : Integrable (Function.uncurry g) (μ.prod m) := by
    apply Continuous.integrable_of_hasCompactSupport (by unfold g Function.uncurry; fun_prop)
    refine HasCompactSupport.of_support_subset_isCompact
      ((hs.prod hc).image (f := fun a : (P) × F => (a.1,a.2-a.1.1)) (by fun_prop)) ?_
    rintro ⟨z,w⟩ h
    obtain ⟨h1,h2⟩ := mul_ne_zero_iff.mp (show f z * k (z.1+w) ≠ 0 from h)
    exact ⟨(z,z.1+w),⟨subset_tsupport _ h1,subset_tsupport _ h2⟩, by simp⟩
  let g' (z : P) (w : F) := f (z.1 - w,z.2) * k z.1
  have ig' : Integrable (Function.uncurry g') (μ.prod m) := by
    apply Continuous.integrable_of_hasCompactSupport (by unfold g' Function.uncurry; fun_prop)
    refine HasCompactSupport.of_support_subset_isCompact
      ((hs.prod hc).image (f := fun a : (P) × F => ((a.2,a.1.2),a.2-a.1.1)) (by fun_prop)) ?_
    rintro ⟨z,w⟩ h
    obtain ⟨h1,h2⟩ := mul_ne_zero_iff.mp (show f (z.1-w,z.2) * k z.1 ≠ 0 from h)
    exact ⟨((z.1-w,z.2),z.1),⟨subset_tsupport _ h1,subset_tsupport _ h2⟩, by simp⟩
  calc
    _ = ∫ z, ∫ w, g z w ∂m ∂μ := by
      simp only [g, integral_const_mul, integral_add_left_eq_self, integral_mul_const]
    _ = ∫ w, ∫ z, g z w ∂μ ∂m := integral_integral_swap ig
    _ = ∫ w, ∫ z, g' z w ∂μ ∂m := by
      apply integral_congr_ae
      filter_upwards with w
      rw [← hi w (fun z => g' z w)]
      simp [g,g']
    _ = ∫ z, ∫ w, g' z w ∂m ∂μ := (integral_integral_swap ig').symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with z
      simp only [g',integral_mul_const, sub_eq_add_neg]
      rw [integral_neg_eq_self (fun w => f (z.1+w,z.2)), integral_add_left_eq_self (fun w => f (w,z.2))]

private theorem scale (μ : Measure (P)) [IsFiniteMeasureOnCompacts μ]
    (hi : ∀ (w : F) (f : P → ℂ), (∫ z, f (z.1+w,z.2) ∂μ) = ∫ z, f z ∂μ)
    (b : Fˣ) (f : P → ℂ) (hf : Continuous f) (hs : HasCompactSupport f) :
    (∫ z, f ((b : F)*z.1,z.2) ∂μ) =
      (LocalField.residueNormalizedAbsoluteValue F (b : F) : ℂ)⁻¹ * ∫ z, f z ∂μ := by
  let m := Measure.addHaar (G := F)
  obtain ⟨V,hv,hc,h0,-⟩ := window (x := (0 : F)) Filter.univ_mem
  let k := V.indicator (fun _ => (1 : ℂ))
  have hk : Continuous k := hv.continuous_indicator continuous_const
  have hK : HasCompactSupport k := HasCompactSupport.of_support_subset_isCompact hc
    Set.support_indicator_subset
  have hne : (∫ t, k t ∂m) ≠ 0 := by
    have hp := hv.isOpen.measure_pos m ⟨0,h0⟩
    simpa [k,integral_indicator hv.isOpen.measurableSet, measureReal_def] using
      (ENNReal.toReal_pos hp.ne' hc.measure_lt_top.ne).ne'
  let g := fun z : P => f ((b : F)*z.1,z.2)
  have hg : Continuous g := by unfold g; fun_prop
  have hG : HasCompactSupport g := by
    apply HasCompactSupport.of_support_subset_isCompact
      (hs.image (f := fun z : P => (↑(b⁻¹)*z.1,z.2)) (by fun_prop))
    intro z hz
    exact ⟨_,subset_tsupport f (show f ((b : F)*z.1,z.2) ≠ 0 from hz), by simp⟩
  apply mul_right_cancel₀ hne
  rw [mul_assoc, average μ hi m k hk hK g hg hG, average μ hi m k hk hK f hf hs, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  have hm : Measurable (fun x : F => (b : F) * x) := (continuous_const.mul continuous_id).measurable
  have ht : Continuous (fun x : F => f (x,z.2)) := by fun_prop
  unfold g
  rw [← integral_map_of_stronglyMeasurable hm ht.stronglyMeasurable,
    map_mul_residueAbsolute F m (b : F) b.ne_zero, integral_smul_nnreal_measure,
    NNReal.smul_def, NNReal.coe_inv, Complex.real_smul, Complex.ofReal_inv, mul_assoc]
  rfl
end Average

def dil (b : Fˣ) (z : P) : P := (z.1,z.2*b)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem rep_mul (z y : P) : rep z * rep y = rep (z.1 * ↑(y.2⁻¹) + y.1,z.2*y.2) := by
  apply Units.ext
  rw [Units.val_mul, val_rep, val_rep, val_rep]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two,mul_comm]

variable [CharZero F] {q : F × F}

theorem chart_scale (hd : ¬ IsSquare q.2) (ν : Measure (Space q)) [ν.Regular]
    (hr : ∀ g, MeasurePreserving (rightTranslate (glCentralizer (companion q)) g) ν ν)
    (b : Fˣ) (f : P → ℂ) (hf : Continuous f) (hs : HasCompactSupport f) :
    (LocalField.residueNormalizedAbsoluteValue F (b : F) : ℂ) *
      (∫ a, f (dil b (chart q hd a)) ∂ν) = ∫ a, f (chart q hd a) ∂ν := by
  let : MeasurableSpace F := borel _
  have : BorelSpace F := ⟨rfl⟩
  let : MeasurableSpace Fˣ := borel _
  have : BorelSpace Fˣ := ⟨rfl⟩
  have : SecondCountableTopology F := GeneralLocalField.secondCountableTopology F
  have : SecondCountableTopology Fˣ := Units.isEmbedding_val₀.secondCountableTopology
  let e := chart q hd
  let μ := ν.map e
  have : μ.Regular := Measure.Regular.map e
  have push (h : P → ℂ) : (∫ z, h z ∂μ) = ∫ a, h (e a) ∂ν :=
    integral_map_equiv e.toMeasurableEquiv h
  have inv (y : P) (h : P → ℂ) :
      (∫ z, h (z.1 * ↑(y.2⁻¹) + y.1,z.2*y.2) ∂μ) = ∫ z, h z ∂μ := by
    rw [push,push]
    refine Eq.trans ?_ ((hr (rep y)).integral_comp
      (rightTranslate _ _).toMeasurableEquiv.measurableEmbedding (fun a => h (e a)))
    apply integral_congr_ae
    filter_upwards with a
    obtain ⟨z,rfl⟩ := e.symm.surjective a
    rw [e.apply_symm_apply]
    change _ = h (e (leftQuotientMap _ (rep z * rep y)))
    rw [rep_mul]
    exact congrArg h (e.apply_symm_apply _).symm
  have hi (w : F) (h : P → ℂ) : (∫ z, h (z.1+w,z.2) ∂μ) = ∫ z, h z ∂μ := by
    simpa using inv (w,1) h
  have H := scale μ hi b f hf hs
  have E := inv (0,b) (fun z => f ((b : F)*z.1,z.2))
  have HE : (∫ z, f (dil b z) ∂μ) = ∫ z, f ((b : F)*z.1,z.2) ∂μ := by
    have he (x : F) : (b : F) * (x * (b : F)⁻¹) = x := by field_simp
    simpa [dil,he] using E
  rw [← push (fun z => f (dil b z)), ← push f, HE, H, mul_inv_cancel_left₀]
  exact Complex.ofReal_ne_zero.mpr ((LocalField.residueNormalizedAbsoluteValue F).pos b.ne_zero).ne'

end Langlands.KazhdanPatterson.Nonsplit
