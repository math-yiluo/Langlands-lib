import Mathlib.Analysis.Fourier.Inversion
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.RepresentationTheory.Basic
import Mathlib.Tactic

/-! # Restriction of multiplier identities to the zero height -/

noncomputable section
set_option autoImplicit false

open MeasureTheory FourierTransform
open scoped RealInnerProductSpace FourierTransform Real

namespace Langlands.Stabilization.Ordinary.Spectral.HeightDescent

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {H : Type*} [TopologicalSpace H] [MeasurableSpace H] [BorelSpace H]
  [SecondCountableTopology H] [T2Space H]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A product chart with additive first coordinate, written in the order
positive split centre times norm-one group. -/
structure Chart (V H A : Type*) [Add V] [TopologicalSpace V] [Mul H] [TopologicalSpace H]
    [Mul A] [TopologicalSpace A] extends V × H ≃ₜ A where
  mul : ∀ v h w k, toFun (v + w, h * k) = toFun (v, h) * toFun (w, k)

omit [T2Space H] in
private theorem zero_slice [CompleteSpace E] (m : Measure H) [IsFiniteMeasureOnCompacts m] [SFinite m]
    (p : V × H → E) (hp : Continuous p) (hs : HasCompactSupport p)
    (ht : ∀ ξ : V, (∫ z, Complex.exp ((↑(-2 * π * ⟪z.1, ξ⟫) * Complex.I)) • p z
      ∂((volume : Measure V).prod m)) = 0) : (∫ h, p (0, h) ∂m) = 0 := by
  let q (v : V) := ∫ h, p (v, h) ∂m
  have hq : Continuous q := by
    apply continuousOn_univ.mp
    refine continuousOn_integral_of_compact_support (μ := m)
      ((show IsCompact (tsupport p) from hs).image continuous_snd) hp.continuousOn ?_
    intro v h _ hh
    by_contra hn
    exact hh ⟨(v,h), subset_tsupport p hn, rfl⟩
  have hi : Integrable q := (hp.integrable_of_hasCompactSupport
    (μ := (volume : Measure V).prod m) hs).integral_prod_left
  have hz : 𝓕 q = 0 := by
    funext ξ
    rw [Real.fourier_eq']
    let r (z : V × H) := Complex.exp ((↑(-2 * π * ⟪z.1, ξ⟫) * Complex.I))
    have hr : Continuous r := by unfold r; fun_prop
    have hi' : Integrable (fun z => r z • p z) ((volume : Measure V).prod m) :=
      (hr.smul hp).integrable_of_hasCompactSupport hs.smul_left
    have h := ht ξ
    rw [integral_prod _ hi'] at h
    simpa only [r, q, integral_smul, Pi.zero_apply] using h
  have hfi : Integrable (𝓕 q) := by rw [hz]; exact integrable_zero _ _ _
  have he := hq.fourierInv_fourier_eq hi hfi
  rw [hz] at he
  change q 0 = 0
  rw [← he, Real.fourierInv_eq']
  simp

variable [Group H] [IsTopologicalGroup H]
  {A : Type*} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
  [MeasurableSpace A] [BorelSpace A] [T2Space A]

namespace Chart

variable (d : Chart V H A)

local notation "e" => d.toHomeomorph

omit [T2Space H] in
theorem haar (m : Measure H) [m.IsHaarMeasure] [SFinite m] :
    (((volume : Measure V).prod m).map e).IsHaarMeasure where
  lt_top_of_isCompact K hK := by
    rw [Measure.map_apply (e).measurable hK.measurableSet]
    exact ((e).isCompact_preimage.mpr hK).measure_lt_top
  toIsOpenPosMeasure := (e).continuous.isOpenPosMeasure_map (e).surjective
  map_mul_left_eq_self := by
    intro x
    obtain ⟨⟨v, h⟩, rfl⟩ := (e).surjective x
    let t : V × H → V × H := Prod.map (v + ·) (h * ·)
    have ht : Measurable t := (measurable_const.add measurable_id).prodMap
      (measurable_const.mul measurable_id)
    have hmap : Measure.map t ((volume : Measure V).prod m) = (volume : Measure V).prod m := by
      rw [show t = Prod.map (v + ·) (h * ·) from rfl, ← Measure.map_prod_map (volume : Measure V) m
        (measurePreserving_add_left volume v).measurable (measurePreserving_mul_left m h).measurable,
        (measurePreserving_add_left volume v).map_eq, (measurePreserving_mul_left m h).map_eq]
    have he : (e (v, h) * ·) ∘ e = e ∘ t := funext fun ⟨w,k⟩ => (d.mul v h w k).symm
    rw [Measure.map_map (show Measurable (e (v,h) * ·) from
      (continuous_const.mul continuous_id).measurable) (e).measurable, he,
      ← Measure.map_map (e).measurable ht, hmap]

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H] [T2Space H]
    [MeasurableSpace A] [BorelSpace A] [T2Space A] [IsTopologicalGroup A]
    [IsTopologicalGroup H] in
theorem coord_mul (x y : A) : (e).symm (x * y) =
    (((e).symm x).1 + ((e).symm y).1, ((e).symm x).2 * ((e).symm y).2) := by
  apply (e).injective
  rw [(e).apply_symm_apply]
  exact ((congrArg₂ (· * ·) ((e).apply_symm_apply x) ((e).apply_symm_apply y)).symm.trans
    (d.mul _ _ _ _).symm)

/-- Extend a representation trivially along the split centre and twist it
by a unitary height character. -/
def twist (ρ : Representation ℂ H E) (ξ : V) : Representation ℂ A E where
  toFun x := Complex.exp ((↑(-2 * π * ⟪((e).symm x).1, ξ⟫) * Complex.I)) • ρ ((e).symm x).2
  map_one' := by
    have ho : e (0, 1) = 1 := by
      have h := d.mul 0 1 0 1
      simp only [zero_add, one_mul] at h
      exact mul_left_cancel (h.symm.trans (mul_one _).symm)
    have he : (e).symm 1 = (0, 1) := (e).symm_apply_eq.mpr ho.symm
    simp [he]
  map_mul' x y := by
    rw [d.coord_mul]
    simp only [inner_add_left, mul_add, Complex.ofReal_add, add_mul, Complex.exp_add, map_mul,
      smul_mul_assoc, mul_smul_comm, mul_smul]
    exact smul_comm _ _ _

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H] [T2Space H]
    [MeasurableSpace A] [BorelSpace A] [T2Space A] [IsTopologicalGroup A]
    [IsTopologicalGroup H] in
theorem continuous_twist (ρ : Representation ℂ H E) (ξ : V) (u : E)
    (hc : Continuous (fun h => ρ h u)) : Continuous (fun x => d.twist ρ ξ x u) := by
  change Continuous (fun x =>
    Complex.exp ((↑(-2 * π * ⟪((e).symm x).1, ξ⟫) * Complex.I)) • ρ ((e).symm x).2 u)
  exact Continuous.smul (by fun_prop) (hc.comp (e).symm.continuous.snd)

omit [IsTopologicalGroup H] [IsTopologicalGroup A] [T2Space A] in
/-- An integrated scalar identity independent of the unitary height twist
restricts to the same identity at height zero. -/
theorem integral [CompleteSpace E] (m : Measure H) [m.IsHaarMeasure] [SFinite m]
    (ρ : Representation ℂ H E) (u : E) (hc : Continuous (fun h => ρ h u))
    (f g : A → ℂ) (hf : Continuous f) (hf' : HasCompactSupport f)
    (hg : Continuous g) (hg' : HasCompactSupport g) (c : ℂ)
    (ht : ∀ ξ : V, (∫ x, g x • d.twist ρ ξ x u ∂(((volume : Measure V).prod m).map e)) =
      c • ∫ x, f x • d.twist ρ ξ x u ∂(((volume : Measure V).prod m).map e)) :
    (∫ h, g (e (0,h)) • ρ h u ∂m) = c • ∫ h, f (e (0,h)) • ρ h u ∂m := by
  let μ := (volume : Measure V).prod m
  let v (a : A → ℂ) (z : V × H) := a (e z) • ρ z.2 u
  have vc (a : A → ℂ) (ha : Continuous a) : Continuous (v a) :=
    (ha.comp (e).continuous).smul (hc.comp continuous_snd)
  have vs (a : A → ℂ) (ha : HasCompactSupport a) : HasCompactSupport (v a) :=
    (ha.comp_homeomorph e).smul_right
  have vi (a : A → ℂ) (ha : Continuous a) (hs : HasCompactSupport a) :
      Integrable (fun h => v a (0,h)) m := by
    refine ((vc a ha).comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport ?_
    apply HasCompactSupport.of_support_subset_isCompact
      ((show IsCompact (tsupport (v a)) from vs a hs).image continuous_snd)
    exact fun h hh => ⟨(0,h), subset_tsupport (v a) hh, rfl⟩
  change (∫ h, v g (0,h) ∂m) = c • ∫ h, v f (0,h) ∂m
  rw [← sub_eq_zero, ← integral_smul, ← integral_sub (vi g hg hg')
    (show Integrable (fun h => c • v f (0,h)) m from (vi f hf hf').smul c)]
  refine zero_slice m (v g - c • v f) ((vc g hg).sub ((vc f hf).const_smul c))
    ((vs g hg').sub ((vs f hf').smul_left)) ?_
  intro ξ
  let r (z : V × H) := Complex.exp ((↑(-2 * π * ⟪z.1, ξ⟫) * Complex.I))
  have hr : Continuous r := by unfold r; fun_prop
  have hi (a : A → ℂ) (ha : Continuous a) (hs : HasCompactSupport a) :
      Integrable (fun z => r z • v a z) μ :=
    (hr.smul (vc a ha)).integrable_of_hasCompactSupport (vs a hs).smul_left
  have heq (a : A → ℂ) : (∫ x, a x • d.twist ρ ξ x u ∂(μ.map (e).toMeasurableEquiv)) =
      ∫ z, r z • v a z ∂μ := by
    rw [integral_map_equiv]
    apply integral_congr_ae
    filter_upwards with z
    change a (e z) • (r ((e).symm (e z)) • ρ ((e).symm (e z)).2 u) = _
    rw [(e).symm_apply_apply]
    exact smul_comm _ _ _
  have ht' := ht ξ
  change (∫ x, g x • d.twist ρ ξ x u ∂(μ.map (e).toMeasurableEquiv)) =
    c • ∫ x, f x • d.twist ρ ξ x u ∂(μ.map (e).toMeasurableEquiv) at ht'
  rw [heq, heq, ← sub_eq_zero, ← integral_smul,
    ← integral_sub (hi g hg hg')
      (show Integrable (fun z => c • r z • v f z) μ from (hi f hf hf').smul c)] at ht'
  refine Eq.trans (integral_congr_ae ?_) ht'
  filter_upwards with z
  simp only [Pi.sub_apply, Pi.smul_apply, smul_sub]
  rw [smul_comm _ c]

end Chart
end Langlands.Stabilization.Ordinary.Spectral.HeightDescent
