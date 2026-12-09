import Langlands.Analysis.LocalConvolutionContinuity
import Langlands.Representation.Archimedean.CompactUnitaryFiniteDensity
import Langlands.Representation.CompactRepresentativeWeights
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.UrysohnsLemma

/-! # Uniform density of representative weights on a compact group -/

noncomputable section

open Filter Function Langlands.CompactRepresentativeWeights MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology

set_option autoImplicit false

namespace Langlands.Archimedean

variable {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [T2Space K] [MeasurableSpace K] [BorelSpace K]
  (ν : Measure K) [ν.IsHaarMeasure] [IsProbabilityMeasure ν]

local notation "L₂" => Lp ℂ 2 ν

private def leftIsometry (g : K) : L₂ →ₗᵢ[ℂ] L₂ :=
  Lp.compMeasurePreservingₗᵢ ℂ (fun k ↦ g⁻¹ * k) (measurePreserving_mul_left ν g⁻¹)

/-- Left translation on the Hilbert space of square integrable functions on
the compact group. -/
def compactLeftRegularL2 : K →* (L₂ →L[ℂ] L₂) where
  toFun g := (leftIsometry ν g).toContinuousLinearMap
  map_one' := by
    apply ContinuousLinearMap.ext
    intro f
    change leftIsometry ν 1 f = f
    apply Lp.ext
    exact (Lp.coeFn_compMeasurePreserving f (measurePreserving_mul_left ν (1 : K)⁻¹)).trans
      (Eventually.of_forall fun k ↦ by simp [Function.comp_apply])
  map_mul' g h := by
    apply ContinuousLinearMap.ext
    intro f
    change leftIsometry ν (g * h) f = leftIsometry ν g (leftIsometry ν h f)
    apply Lp.ext
    have h₁ := Lp.coeFn_compMeasurePreserving f (measurePreserving_mul_left ν (g * h)⁻¹)
    have h₂ := Lp.coeFn_compMeasurePreserving (leftIsometry ν h f) (measurePreserving_mul_left ν g⁻¹)
    have h₃ := (measurePreserving_mul_left ν g⁻¹).quasiMeasurePreserving.ae_eq_comp
      (Lp.coeFn_compMeasurePreserving f (measurePreserving_mul_left ν h⁻¹))
    exact h₁.trans ((h₂.trans h₃).trans
      (Eventually.of_forall fun k ↦ by simp [Function.comp_apply, mul_inv_rev, mul_assoc])).symm

omit [T2Space K] [IsProbabilityMeasure ν] in
/-- The left regular action is jointly continuous for the `L²` norm. -/
theorem isContinuousRepresentation_compactLeftRegularL2 :
    IsContinuousRepresentation (compactLeftRegularL2 ν) := by
  let R := compactLeftRegularL2 ν
  apply continuous_iff_continuousAt.mpr
  rintro ⟨g, f⟩
  change Tendsto (fun p : K × L₂ ↦ R p.1 p.2) (𝓝 (g, f)) (𝓝 (R g f))
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have ho : Continuous (fun k ↦ R k f) := Langlands.Analysis.continuous_leftTranslate_lp ν f
  have ht : Tendsto (fun p : K × L₂ ↦ ‖p.2 - f‖ + ‖R p.1 f - R g f‖)
      (𝓝 (g, f)) (𝓝 0) := by
    have hc : Continuous (fun p : K × L₂ ↦ ‖p.2 - f‖ + ‖R p.1 f - R g f‖) :=
      (continuous_snd.sub continuous_const).norm.add
        ((ho.comp continuous_fst).sub continuous_const).norm
    simpa only [sub_self, norm_zero, add_zero] using hc.tendsto (g, f)
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ht
  exact Filter.Eventually.of_forall fun p ↦ calc
    _ = ‖R p.1 (p.2 - f) + (R p.1 f - R g f)‖ := by rw [map_sub]; congr 1; abel
    _ ≤ ‖R p.1 (p.2 - f)‖ + ‖R p.1 f - R g f‖ := norm_add_le _ _
    _ = _ := congrArg (· + ‖R p.1 f - R g f‖) ((leftIsometry ν p.1).norm_map _)

omit [IsProbabilityMeasure ν] in
private theorem compactLeftRegularL2_ne_of_ne {g h : K} (hgh : g ≠ h) :
    ∃ f : L₂, compactLeftRegularL2 ν g⁻¹ f ≠ compactLeftRegularL2 ν h⁻¹ f := by
  obtain ⟨φ, hg, hh, _⟩ := exists_continuous_zero_one_of_isClosed
    (isClosed_singleton (X := K) (x := g)) (isClosed_singleton (X := K) (x := h)) (by simp [hgh])
  let ψ : K → ℂ := fun k ↦ (φ k : ℂ)
  have hc : Continuous ψ := Complex.continuous_ofReal.comp φ.continuous
  have hm : MemLp ψ 2 ν := hc.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine ⟨hm.toLp ψ, fun he ↦ ?_⟩
  have hae (k : K) : (compactLeftRegularL2 ν k⁻¹ (hm.toLp ψ) : K → ℂ) =ᵐ[ν]
      fun x ↦ ψ (k * x) := by
    change (Lp.compMeasurePreserving (fun x ↦ k⁻¹⁻¹ * x) (measurePreserving_mul_left ν k⁻¹⁻¹)
      (hm.toLp ψ) : K → ℂ) =ᵐ[ν] _
    filter_upwards [Lp.coeFn_compMeasurePreserving (hm.toLp ψ) (measurePreserving_mul_left ν k⁻¹⁻¹),
      (measurePreserving_mul_left ν k⁻¹⁻¹).quasiMeasurePreserving.ae_eq_comp hm.coeFn_toLp] with x hx hy
    simpa only [Function.comp_apply, inv_inv] using hx.trans hy
  have hl (k : K) : Continuous (fun x ↦ ψ (k * x)) :=
    hc.comp (continuous_const.mul continuous_id)
  have hae' := hae h
  rw [← he] at hae'
  have hgh' := congrFun (((hl g).ae_eq_iff_eq (μ := ν) (hl h)).mp ((hae g).symm.trans hae')) 1
  change ψ (g * 1) = ψ (h * 1) at hgh'
  rw [mul_one, mul_one] at hgh'
  have h₀ : ψ g = 0 := by simp [ψ, hg (Set.mem_singleton g)]
  have h₁ : ψ h = 1 := by simp [ψ, hh (Set.mem_singleton h)]
  rw [h₀, h₁] at hgh'
  exact zero_ne_one hgh'

include ν in
/-- Distinct inverse translations on the compact group differ already on an
`L²` vector with finite-dimensional orbit span. -/
theorem exists_finiteVector_compactLeftRegularL2_of_ne {g h : K} (hgh : g ≠ h) :
    ∃ v : L₂, FiniteVectors.IsFiniteVector
        (ContinuousLinearMap.toLinearMapRingHom.toMonoidHom.comp (compactLeftRegularL2 ν)) v ∧
      compactLeftRegularL2 ν g⁻¹ v ≠ compactLeftRegularL2 ν h⁻¹ v := by
  let R := compactLeftRegularL2 ν
  have hd := dense_finiteVectors_of_compactUnitary ν R
    (isContinuousRepresentation_compactLeftRegularL2 ν)
    (fun k v w ↦ (leftIsometry ν k).inner_map_map v w)
  by_contra! hcon
  obtain ⟨w, hw⟩ := compactLeftRegularL2_ne_of_ne ν hgh
  apply hw
  exact closure_minimal hcon (isClosed_eq (R g⁻¹).continuous (R h⁻¹).continuous) (hd w)

include ν in
/-- Finite left-translation weights are uniformly dense in the continuous
functions on a compact Hausdorff group. -/
theorem dense_finiteWeights_of_compactGroup :
    Dense (finiteWeights (K := K) : Set C(K, ℂ)) := by
  let R := compactLeftRegularL2 ν
  let σ : Representation ℂ K L₂ := ContinuousLinearMap.toLinearMapRingHom.toMonoidHom.comp R
  have hc := isContinuousRepresentation_compactLeftRegularL2 ν
  have hs : (finiteWeights (K := K)).toSubalgebra.SeparatesPoints := by
    intro g h hgh
    obtain ⟨v, hv, hne⟩ := exists_finiteVector_compactLeftRegularL2_of_ne ν hgh
    let l := innerSL ℂ (R g⁻¹ v - R h⁻¹ v)
    have horbit (w : L₂) : Continuous (fun k ↦ R k w) :=
      hc.comp (continuous_id.prodMk continuous_const)
    let T : σ.IntertwiningMap leftRegular :=
      { toLinearMap :=
          { toFun := fun w ↦ ⟨fun k ↦ l (R k⁻¹ w),
              l.continuous.comp ((horbit w).comp continuous_inv)⟩
            map_add' := fun x y ↦ by ext k; simp
            map_smul' := fun c x ↦ by ext k; simp }
        isIntertwining' := fun k ↦ by
          ext x b
          change l (R b⁻¹ (R k x)) = l (R ((k⁻¹ * b)⁻¹) x)
          rw [mul_inv_rev, inv_inv, map_mul, mul_apply_eq_comp] }
    refine ⟨T v, ⟨T v, hv.map T, rfl⟩, ?_⟩
    intro he
    change l (R g⁻¹ v) = l (R h⁻¹ v) at he
    have he' : l (R g⁻¹ v - R h⁻¹ v) = 0 := by rw [map_sub, he, sub_self]
    exact hne (sub_eq_zero.mp (inner_self_eq_zero.mp he'))
  have htop := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints
    (finiteWeights (K := K)) hs
  rw [dense_iff_closure_eq]
  exact congrArg (fun A : StarSubalgebra ℂ C(K, ℂ) ↦ (A : Set C(K, ℂ))) htop

end Langlands.Archimedean
