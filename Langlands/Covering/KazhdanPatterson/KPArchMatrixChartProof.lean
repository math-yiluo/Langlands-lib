import Langlands.Covering.KazhdanPatterson.KPArchMatrixChartStatement
import Langlands.Geometry.Manifold.OneParameterSubgroupExistence
import Langlands.Geometry.Manifold.ImmersionLeftInverse
import Mathlib.Analysis.Calculus.Deriv.Shift

/-! # Recovering smooth charts from a locally injective representation -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson
open Filter MeasureTheory
open scoped Manifold ContDiff _root_.Topology

namespace MatrixChart

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type} [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
  {A : Type} [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [CompleteSpace A]

omit [CompleteSpace A] in
private theorem local_recovery {φ : E → A} {x : E} (hφ : ContDiffAt ℝ ∞ φ x)
    (hi : Function.Injective (fderiv ℝ φ x)) :
    ∃ ψ : A → E, ContDiffAt ℝ ∞ ψ (φ x) ∧ ∀ᶠ z in 𝓝 x, ψ (φ z) = z := by
  let := FiniteDimensional.complete ℝ E
  let B := fderiv ℝ φ x
  have hB : HasFDerivAt φ B x := (hφ.differentiableAt (by simp)).hasFDerivAt
  obtain ⟨L, hL⟩ := ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional hi
  have hLB : L.comp B = ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) : E →L[ℝ] E) :=
    ContinuousLinearMap.ext fun u => hL u
  have hp : ContDiffAt ℝ ∞ (L ∘ φ) x := L.contDiff.contDiffAt.comp _ hφ
  have hp' : HasFDerivAt (L ∘ φ)
      ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) : E →L[ℝ] E) x := by
    have h := L.hasFDerivAt.comp x hB
    rwa [hLB] at h
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let h := hp.localInverse hp' hn
  have hh : ContDiffAt ℝ ∞ h ((L ∘ φ) x) := hp.to_localInverse hp' hn
  exact ⟨h ∘ L, hh.comp (φ x) L.contDiff.contDiffAt,
    (hp.hasStrictFDerivAt' hp' hn).eventually_left_inverse⟩

omit [TopologicalSpace G] [FiniteDimensional ℝ A] [CompleteSpace A] in
private theorem zero_velocity (r : G →* A) (γ : ℝ → G)
    (hadd : ∀ s t, γ (s + t) = γ s * γ t) (hd : HasDerivAt (r ∘ γ) 0 0) :
    ∀ t, r (γ t) = r (γ 0) := by
  have hall (t : ℝ) : HasDerivAt (r ∘ γ) 0 t := by
    have h : HasDerivAt (r ∘ γ) 0 (t - t) := by simpa using hd
    have h' := (h.comp_sub_const t t).mul_const (r (γ t))
    rw [zero_mul] at h'
    refine h'.congr_of_eventuallyEq (Eventually.of_forall fun u => ?_)
    simp only [Function.comp_apply, ← map_mul, ← hadd, sub_add_cancel]
  exact fun t => is_const_of_deriv_eq_zero (fun u => (hall u).differentiableAt)
    (fun u => (hall u).deriv) t 0

omit [FiniteDimensional ℝ A] [CompleteSpace A] in
private theorem chart_injective (r : G →* A) (hs : ∃ s ∈ 𝓝 (1 : G), Set.InjOn r s)
    (hφ : ContDiffAt ℝ ∞ (r ∘ (extChartAt 𝓘(ℝ, E) (1 : G)).symm)
      (extChartAt 𝓘(ℝ, E) (1 : G) 1)) :
    Function.Injective (fderiv ℝ (r ∘ (extChartAt 𝓘(ℝ, E) (1 : G)).symm)
      (extChartAt 𝓘(ℝ, E) (1 : G) 1)) := by
  let := FiniteDimensional.complete ℝ E
  let e := extChartAt 𝓘(ℝ, E) (1 : G)
  let φ := r ∘ e.symm
  have hB : HasFDerivAt φ (fderiv ℝ φ (e 1)) (e 1) :=
    (hφ.differentiableAt (by simp)).hasFDerivAt
  refine (injective_iff_map_eq_zero _).mpr fun v hv => ?_
  obtain ⟨γ, hγ, hadd, hder⟩ :=
    Langlands.Geometry.Manifold.exists_oneParameterSubgroup_hasDerivAt (G := G) v
  have h0 : γ 0 = 1 := by
    have h := hadd 0 0
    rw [zero_add] at h
    exact mul_left_cancel (show γ 0 * γ 0 = γ 0 * 1 by rw [← h, mul_one])
  have ht : Tendsto γ (𝓝 0) (𝓝 1) := h0 ▸ hγ.continuous.tendsto 0
  have hd : HasDerivAt (r ∘ γ) 0 0 := by
    have h := hB.comp_hasDerivAt_of_eq 0 hder (by simp [e, h0])
    change fderiv ℝ φ (e 1) v = 0 at hv
    rw [hv] at h
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [ht.eventually (extChartAt_source_mem_nhds (I := 𝓘(ℝ, E)) (1 : G))] with t hmem
    show r (γ t) = r (e.symm (e (γ t)))
    rw [e.left_inv hmem]
  obtain ⟨s, hs, hi⟩ := hs
  have heq : (e ∘ γ) =ᶠ[𝓝 0] (fun _ => e 1) := by
    filter_upwards [ht.eventually hs] with t hmem
    have h := zero_velocity r γ hadd hd t
    rw [h0] at h
    exact congrArg e (hi hmem (mem_of_mem_nhds hs) h)
  exact hder.unique ((hasDerivAt_const (0 : ℝ) (e 1)).congr_of_eventuallyEq heq)

end MatrixChart

open MatrixChart

/-- Continuous maps into the group can be tested in the unit group charts. -/
theorem kpArchMatrixChart : KPArchMatrixChartStatement := by
  intro E _ _ _ G _ _ _ _ _ _ _ A _ _ _ _ q hq hs F _ _ M _ _ f hf
  let : MeasurableSpace G := borel G
  have : BorelSpace G := ⟨rfl⟩
  have hq' := Langlands.LinearLieGroup.finiteDimensionalUnitHomSmooth E G A Measure.haar q hq
  refine ⟨fun h => hq'.comp h, ?_⟩
  intro h x
  let r : G →* A := (Units.coeHom A).comp q
  have hr : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, A) ∞ r := Units.contMDiff_val.comp hq'
  have hri : ∃ s ∈ 𝓝 (1 : G), Set.InjOn r s := by
    obtain ⟨s, hs, hi⟩ := hs
    exact ⟨s, hs, fun _ ha _ hb eq => hi ha hb (Units.ext eq)⟩
  let e := extChartAt 𝓘(ℝ, E) (1 : G)
  have hφ : ContDiffAt ℝ ∞ (r ∘ e.symm) (e 1) := by
    have he : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ e.symm (e 1) := by
      have hc := contMDiffWithinAt_extChartAt_symm_range (I := 𝓘(ℝ, E)) (n := ∞) (1 : G)
        (mem_extChartAt_target (1 : G))
      rwa [modelWithCornersSelf_coe, Set.range_id, contMDiffWithinAt_univ] at hc
    exact contMDiffAt_iff_contDiffAt.mp ((hr _).comp _ he)
  obtain ⟨ψ, hψ, hleft⟩ := local_recovery hφ (chart_injective r hri hφ)
  have hrec : ∀ᶠ u in 𝓝 (1 : G), ψ (r u) = e u := by
    have he : ContinuousAt e (1 : G) := contMDiffAt_extChartAt (n := ∞) |>.continuousAt
    filter_upwards [he.eventually hleft, extChartAt_source_mem_nhds (I := 𝓘(ℝ, E)) (1 : G)]
      with u hu hmem
    simpa only [Function.comp_apply, e.left_inv hmem] using hu
  let z : M → G := fun y => (f x)⁻¹ * f y
  have hz : z x = 1 := inv_mul_cancel _
  have hzc : ContinuousAt z x := (continuous_const.mul hf).continuousAt
  have hqz : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, A) ∞ (q ∘ z) := by
    have heq : q ∘ z = (fun _ : M => q (f x)⁻¹) * (q ∘ f) := by
      ext y
      simp [z]
    rw [heq]
    exact contMDiff_const.mul h
  have hrz : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, A) ∞ (r ∘ z) := Units.contMDiff_val.comp hqz
  have hψ' : ContMDiffAt 𝓘(ℝ, A) 𝓘(ℝ, E) ∞ ψ ((r ∘ z) x) := by
    rw [contMDiffAt_iff_contDiffAt, Function.comp_apply, hz]
    simpa only [Function.comp_apply, e, extChartAt_to_inv] using hψ
  have hzs : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ z x := by
    refine contMDiffAt_iff_target.mpr ⟨hzc, ?_⟩
    rw [hz]
    have ht : Tendsto z (𝓝 x) (𝓝 1) := hz ▸ hzc.tendsto
    exact (hψ'.comp x (hrz x)).congr_of_eventuallyEq ((ht.eventually hrec).mono
      fun _ hu => hu.symm)
  have hback : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ (fun y => f x * z y) x :=
    contMDiffAt_const.mul hzs
  simpa only [z, mul_inv_cancel_left] using hback

end Langlands.KazhdanPatterson
