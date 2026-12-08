import Langlands.Covering.GenuineAutomorphicForms
import Mathlib.Topology.Homotopy.Lifting

/-! # Lifts of archimedean charts and their smooth pullbacks -/

open Filter Set
open scoped Classical ContDiff Manifold Topology Matrix.Norms.Operator

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.GenuineAutomorphic

open Langlands.Global

variable {K : Type*} [Field K] [NumberField K] {r : ℕ}
  {E : Type*} [Group E] [TopologicalSpace E]
  {p : E →* AdelicGL K r}

local notation "G∞" => ArchimedeanGL K r
local notation "𝓘∞" => 𝓘(ℝ, ArchimedeanMatrix K r)
local notation "coords" => archimedeanGLCoordinates K r

section Lift

variable {V : Type*} [TopologicalSpace V] [SimplyConnectedSpace V] [LocallyPathConnectedSpace V]

private theorem exists_archimedeanChartLift
    (hp : IsCoveringMap p) (a : C(V, G∞)) (x₀ : V) (e₀ : E)
    (he₀ : p e₀ = AdelicGL.ofInfinite K r ((coords).symm (a x₀))) :
    ∃ lift : C(V, E), lift x₀ = e₀ ∧
      p ∘ lift = fun x => AdelicGL.ofInfinite K r ((coords).symm (a x)) := by
  let base : C(V, AdelicGL K r) :=
    ⟨fun x => AdelicGL.ofInfinite K r ((coords).symm (a x)),
      (AdelicGL.ofInfinite K r).continuous.comp ((coords).symm.continuous.comp a.continuous)⟩
  exact (hp.existsUnique_continuousMap_lifts base x₀ e₀ he₀).exists

/-- The continuous lift of an archimedean chart through a specified point over the chart. -/
def archimedeanChartLift (hp : IsCoveringMap p) (a : C(V, G∞)) (x₀ : V) (e₀ : E)
    (he₀ : p e₀ = AdelicGL.ofInfinite K r ((coords).symm (a x₀))) : C(V, E) :=
  (exists_archimedeanChartLift hp a x₀ e₀ he₀).choose

theorem archimedeanChartLift_basepoint (hp : IsCoveringMap p) (a : C(V, G∞)) (x₀ : V) (e₀ : E)
    (he₀ : p e₀ = AdelicGL.ofInfinite K r ((coords).symm (a x₀))) :
    archimedeanChartLift hp a x₀ e₀ he₀ x₀ = e₀ :=
  (exists_archimedeanChartLift hp a x₀ e₀ he₀).choose_spec.1

theorem projection_archimedeanChartLift (hp : IsCoveringMap p) (a : C(V, G∞)) (x₀ : V) (e₀ : E)
    (he₀ : p e₀ = AdelicGL.ofInfinite K r ((coords).symm (a x₀))) (x : V) :
    p (archimedeanChartLift hp a x₀ e₀ he₀ x) =
      AdelicGL.ofInfinite K r ((coords).symm (a x)) :=
  congrFun (exists_archimedeanChartLift hp a x₀ e₀ he₀).choose_spec.2 x

end Lift

variable [IsTopologicalGroup E]

/-- Two continuous lifts of the same map on a preconnected set differ by one
left factor in the kernel of the projection. -/
theorem exists_mul_eqOn_of_projection_eqOn (hp : IsCoveringMap p) {V : Type*}
    [TopologicalSpace V] {U : Set V} (hU : IsPreconnected U) {f g : V → E}
    (hf : ContinuousOn f U) (hg : ContinuousOn g U) (hproj : EqOn (p ∘ f) (p ∘ g) U)
    {x₀ : V} (hx₀ : x₀ ∈ U) :
    ∃ c ∈ p.ker, EqOn f (fun x => c * g x) U := by
  let c := f x₀ * (g x₀)⁻¹
  have hc : p c = 1 := by
    change p (f x₀ * (g x₀)⁻¹) = 1
    rw [map_mul, map_inv, show p (f x₀) = p (g x₀) from hproj hx₀, mul_inv_cancel]
  refine ⟨c, hc, hp.eqOn_of_comp_eqOn hU hf (continuousOn_const.mul hg) ?_ hx₀ ?_⟩
  · intro x hx
    change p (f x) = p (c * g x)
    rw [map_mul, hc, one_mul]
    exact hproj hx
  · simp [c, mul_assoc]

/-- Composing a smooth section with a continuous lift of a smooth archimedean
chart gives a smooth function of the chart parameter. -/
theorem IsArchimedeanSmooth.contDiffOn_comp_archimedeanLift {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {U : Set V} (hU : IsOpen U)
    {chart : V → G∞} (hChart : ContMDiffOn 𝓘(ℝ, V) 𝓘∞ ∞ chart U)
    {lift : V → E} (hLift : ContinuousOn lift U)
    (hProj : ∀ x ∈ U, p (lift x) = AdelicGL.ofInfinite K r ((coords).symm (chart x)))
    {φ : E → ℂ} (hφ : IsArchimedeanSmooth p φ) (e : E) :
    ContDiffOn ℝ ∞ (fun x => φ (e * lift x)) U := by
  apply ContMDiffOn.contDiffOn
  intro x hx
  obtain ⟨h, hh⟩ := hφ (e * lift x)
  have ht : Tendsto (fun y => (lift x)⁻¹ * lift y) (𝓝 x) (𝓝 1) := by
    have hconst : Tendsto (fun _ : V => (lift x)⁻¹) (𝓝 x) (𝓝 (lift x)⁻¹) := tendsto_const_nhds
    simpa only [inv_mul_cancel] using hconst.mul
      ((hLift x hx).continuousAt (hU.mem_nhds hx)).tendsto
  have he : (fun y => φ (e * lift y)) =ᶠ[𝓝 x]
      fun y => h.val ((coords).symm ((chart x)⁻¹ * chart y)) := by
    filter_upwards [ht hh, hU.mem_nhds hx] with y hy hyU
    have hp' : p ((lift x)⁻¹ * lift y) =
        AdelicGL.ofInfinite K r ((coords).symm ((chart x)⁻¹ * chart y)) := by
      simp only [map_mul, map_inv, hProj x hx, hProj y hyU]
    simpa only [mul_assoc, mul_inv_cancel_left] using hy _ hp'
  have hSmooth : ContMDiff 𝓘∞ 𝓘(ℝ, ℂ) ∞ (fun y : G∞ => h.val ((coords).symm y)) := h.property
  have hLeft : ContMDiff 𝓘∞ 𝓘∞ ∞ (fun y : G∞ => (chart x)⁻¹ * y) :=
    contMDiff_const.mul contMDiff_id
  have hAt := (hSmooth.comp hLeft).contMDiffAt.comp x
    ((hChart x hx).contMDiffAt (hU.mem_nhds hx))
  exact (hAt.congr_of_eventuallyEq he).contMDiffWithinAt

end Langlands.Covering.GenuineAutomorphic
