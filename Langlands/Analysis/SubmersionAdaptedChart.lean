import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Complex.Basic

/-! # Adapted charts for submersions with a section -/

noncomputable section

open Set Filter Topology

namespace Langlands.Analysis.AdaptedChart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- A `C²` map `f` with a `C²` section `σ` near `s₀`. -/
structure SectionedSubmersion (f : E → F) (σ : F → E) (s₀ : F) : Prop where
  contDiffAt_map : ContDiffAt ℂ 2 f (σ s₀)
  contDiffAt_section : ContDiffAt ℂ 2 σ s₀
  section_eq : ∀ᶠ s in 𝓝 s₀, f (σ s) = s

variable {f : E → F} {σ : F → E} {s₀ : F}

/-- The fibre direction: the kernel of the derivative of `f` at `σ s₀`. -/
abbrev fiberSpace (f : E → F) (σ : F → E) (s₀ : F) : Submodule ℂ E :=
  LinearMap.ker (fderiv ℂ f (σ s₀) : E →ₗ[ℂ] F)

namespace SectionedSubmersion

variable (h : SectionedSubmersion f σ s₀)
include h

theorem map_section_center : f (σ s₀) = s₀ := h.section_eq.self_of_nhds

theorem hasFDerivAt_map : HasFDerivAt f (fderiv ℂ f (σ s₀)) (σ s₀) :=
  (h.contDiffAt_map.differentiableAt (by norm_num)).hasFDerivAt

theorem hasFDerivAt_section : HasFDerivAt σ (fderiv ℂ σ s₀) s₀ :=
  (h.contDiffAt_section.differentiableAt (by norm_num)).hasFDerivAt

/-- The derivative of `f` is a left inverse of the derivative of `σ`. -/
theorem fderiv_comp_fderiv :
    (fderiv ℂ f (σ s₀)).comp (fderiv ℂ σ s₀) = ContinuousLinearMap.id ℂ F := by
  have h1 : HasFDerivAt (f ∘ σ) ((fderiv ℂ f (σ s₀)).comp (fderiv ℂ σ s₀)) s₀ :=
    h.hasFDerivAt_map.comp s₀ h.hasFDerivAt_section
  have h2 : HasFDerivAt (f ∘ σ) (ContinuousLinearMap.id ℂ F) s₀ :=
    (hasFDerivAt_id s₀).congr_of_eventuallyEq (h.section_eq.mono fun s hs => hs)
  exact h1.unique h2

theorem fderiv_fderiv_apply (s : F) : fderiv ℂ f (σ s₀) (fderiv ℂ σ s₀ s) = s := by
  have := congrArg (fun L : F →L[ℂ] F => L s) h.fderiv_comp_fderiv
  simpa using this

omit h in
/-- The projection onto the fibre direction along the image of the derivative of `σ`. -/
def projection (f : E → F) (σ : F → E) (s₀ : F) (hfσ : ∀ s, fderiv ℂ f (σ s₀) (fderiv ℂ σ s₀ s) = s) :
    E →L[ℂ] fiberSpace f σ s₀ :=
  (ContinuousLinearMap.id ℂ E - (fderiv ℂ σ s₀).comp (fderiv ℂ f (σ s₀))).codRestrict
    (fiberSpace f σ s₀) (fun x => by
      rw [LinearMap.mem_ker]
      simp [hfσ])

end SectionedSubmersion

/-- The adapted coordinates `z ↦ (f z, P (z - σ (f z)))`, with `P` the projection onto the fibre
direction along the image of the derivative of `σ`. -/
def toChart (h : SectionedSubmersion f σ s₀) (z : E) : F × fiberSpace f σ s₀ :=
  (f z, SectionedSubmersion.projection f σ s₀ h.fderiv_fderiv_apply (z - σ (f z)))

namespace SectionedSubmersion

variable (h : SectionedSubmersion f σ s₀)
include h

theorem projection_apply (x : E) :
    (projection f σ s₀ h.fderiv_fderiv_apply x : E) =
      x - fderiv ℂ σ s₀ (fderiv ℂ f (σ s₀) x) := rfl

theorem projection_fderiv_section (s : F) :
    projection f σ s₀ h.fderiv_fderiv_apply (fderiv ℂ σ s₀ s) = 0 := by
  ext1
  rw [h.projection_apply, h.fderiv_fderiv_apply]
  simp

theorem projection_fiber (k : fiberSpace f σ s₀) :
    projection f σ s₀ h.fderiv_fderiv_apply k = k := by
  ext1
  rw [h.projection_apply]
  have hk : fderiv ℂ f (σ s₀) k = 0 := LinearMap.mem_ker.1 k.2
  rw [hk, map_zero, sub_zero]

/-- The derivative of the adapted coordinates at the centre, as a linear equivalence. -/
def chartDeriv : E ≃L[ℂ] F × fiberSpace f σ s₀ :=
  ContinuousLinearEquiv.equivOfInverse
    ((fderiv ℂ f (σ s₀)).prod (projection f σ s₀ h.fderiv_fderiv_apply))
    ((fderiv ℂ σ s₀).coprod (fiberSpace f σ s₀).subtypeL)
    (fun x => by
      simp only [ContinuousLinearMap.coprod_apply, ContinuousLinearMap.prod_apply,
        Submodule.subtypeL_apply, h.projection_apply]
      abel)
    (fun p => by
      obtain ⟨s, k⟩ := p
      have hk : fderiv ℂ f (σ s₀) k = 0 := LinearMap.mem_ker.1 k.2
      refine Prod.ext ?_ ?_
      · change fderiv ℂ f (σ s₀) (fderiv ℂ σ s₀ s + (k : E)) = s
        rw [map_add, h.fderiv_fderiv_apply, hk, add_zero]
      · change projection f σ s₀ h.fderiv_fderiv_apply (fderiv ℂ σ s₀ s + (k : E)) = k
        rw [map_add, h.projection_fderiv_section, zero_add, h.projection_fiber])

theorem contDiffAt_toChart_of {z : E} (hf : ContDiffAt ℂ 2 f z) (hσ : ContDiffAt ℂ 2 σ (f z)) :
    ContDiffAt ℂ 2 (toChart h) z := by
  refine hf.prodMk ?_
  exact (projection f σ s₀ h.fderiv_fderiv_apply).contDiff.contDiffAt.comp z
    (contDiffAt_id.sub (hσ.comp z hf))

theorem contDiffAt_toChart : ContDiffAt ℂ 2 (toChart h) (σ s₀) :=
  h.contDiffAt_toChart_of h.contDiffAt_map (by rw [h.map_section_center]; exact h.contDiffAt_section)

theorem hasFDerivAt_toChart :
    HasFDerivAt (toChart h) (h.chartDeriv : E →L[ℂ] F × fiberSpace f σ s₀) (σ s₀) := by
  have h1 : HasFDerivAt (fun z => σ (f z)) ((fderiv ℂ σ s₀).comp (fderiv ℂ f (σ s₀))) (σ s₀) := by
    have hσ : HasFDerivAt σ (fderiv ℂ σ s₀) (f (σ s₀)) := by
      rw [h.map_section_center]; exact h.hasFDerivAt_section
    exact hσ.comp (σ s₀) h.hasFDerivAt_map
  have h2 := ((projection f σ s₀ h.fderiv_fderiv_apply).hasFDerivAt (x := σ s₀ - σ (f (σ s₀)))).comp
    (σ s₀) ((hasFDerivAt_id (σ s₀)).sub h1)
  have h3 : HasFDerivAt (toChart h) _ (σ s₀) := h.hasFDerivAt_map.prodMk h2
  refine h3.congr_fderiv (ContinuousLinearMap.ext fun x => Prod.ext rfl ?_)
  change projection f σ s₀ h.fderiv_fderiv_apply (x - fderiv ℂ σ s₀ (fderiv ℂ f (σ s₀) x)) =
    projection f σ s₀ h.fderiv_fderiv_apply x
  rw [map_sub, h.projection_fderiv_section, sub_zero]

theorem toChart_section {s : F} (hs : f (σ s) = s) : toChart h (σ s) = (s, 0) := by
  refine Prod.ext hs ?_
  change projection f σ s₀ h.fderiv_fderiv_apply (σ s - σ (f (σ s))) = 0
  rw [hs, sub_self, map_zero]

variable [CompleteSpace E]

/-- The adapted chart: a partial homeomorphism near `σ s₀` given by `toChart`. -/
def chart : OpenPartialHomeomorph E (F × fiberSpace f σ s₀) :=
  h.contDiffAt_toChart.toOpenPartialHomeomorph (toChart h) h.hasFDerivAt_toChart (by norm_num)

@[simp] theorem chart_coe : (h.chart : E → F × fiberSpace f σ s₀) = toChart h := rfl

theorem chart_apply_fst (z : E) : (h.chart z).1 = f z := rfl

theorem chart_center : h.chart (σ s₀) = (s₀, 0) := h.toChart_section h.map_section_center

theorem center_mem_source : σ s₀ ∈ h.chart.source :=
  h.contDiffAt_toChart.mem_toOpenPartialHomeomorph_source h.hasFDerivAt_toChart (by norm_num)

theorem center_mem_target : ((s₀, 0) : F × fiberSpace f σ s₀) ∈ h.chart.target := by
  rw [← h.chart_center]
  exact h.chart.map_source h.center_mem_source

theorem chart_symm_center : h.chart.symm (s₀, 0) = σ s₀ := by
  rw [← h.chart_center]
  exact h.chart.left_inv h.center_mem_source

theorem contDiffAt_chart_symm : ContDiffAt ℂ 2 h.chart.symm (s₀, 0) := by
  refine h.chart.contDiffAt_symm (f₀' := h.chartDeriv) h.center_mem_target ?_ ?_
  · rw [h.chart_symm_center]; exact h.hasFDerivAt_toChart
  · rw [h.chart_symm_center]; exact h.contDiffAt_toChart

theorem eventually_mem_target :
    ∀ᶠ p in 𝓝 ((s₀, 0) : F × fiberSpace f σ s₀), p ∈ h.chart.target :=
  h.chart.open_target.mem_nhds h.center_mem_target

theorem eventually_mem_source : ∀ᶠ z in 𝓝 (σ s₀), z ∈ h.chart.source :=
  h.chart.open_source.mem_nhds h.center_mem_source

/-- Points in adapted coordinates `(s, a)` lie over `s`. -/
theorem eventually_map_chart_symm :
    ∀ᶠ p in 𝓝 ((s₀, 0) : F × fiberSpace f σ s₀), f (h.chart.symm p) = p.1 := by
  filter_upwards [h.eventually_mem_target] with p hp
  have := h.chart.right_inv hp
  exact congrArg Prod.fst this

/-- The section has fibre coordinate `0`. -/
theorem eventually_chart_symm_zero : ∀ᶠ s in 𝓝 s₀, h.chart.symm (s, 0) = σ s := by
  have hσc : ContinuousAt σ s₀ := h.contDiffAt_section.continuousAt
  have hmem : ∀ᶠ s in 𝓝 s₀, σ s ∈ h.chart.source :=
    hσc.preimage_mem_nhds (h.chart.open_source.mem_nhds h.center_mem_source)
  filter_upwards [hmem, h.section_eq] with s hs hfs
  rw [← h.toChart_section hfs]
  exact h.chart.left_inv hs

theorem eventually_chart_symm_chart : ∀ᶠ z in 𝓝 (σ s₀), h.chart.symm (h.chart z) = z := by
  filter_upwards [h.eventually_mem_source] with z hz
  exact h.chart.left_inv hz

theorem eventually_chart_chart_symm :
    ∀ᶠ p in 𝓝 ((s₀, 0) : F × fiberSpace f σ s₀), h.chart (h.chart.symm p) = p := by
  filter_upwards [h.eventually_mem_target] with p hp
  exact h.chart.right_inv hp

theorem continuousAt_chart_symm : ContinuousAt h.chart.symm (s₀, 0) :=
  h.chart.continuousAt_symm h.center_mem_target

theorem continuousAt_chart : ContinuousAt h.chart (σ s₀) :=
  h.chart.continuousAt h.center_mem_source

/-- The adapted coordinates are `C²` near the centre if `f` and `σ` are. -/
theorem eventually_contDiffAt_chart (hf : ∀ᶠ z in 𝓝 (σ s₀), ContDiffAt ℂ 2 f z)
    (hσ : ∀ᶠ s in 𝓝 s₀, ContDiffAt ℂ 2 σ s) :
    ∀ᶠ z in 𝓝 (σ s₀), ContDiffAt ℂ 2 h.chart z := by
  have hfc : ContinuousAt f (σ s₀) := h.contDiffAt_map.continuousAt
  have hσ' : ∀ᶠ z in 𝓝 (σ s₀), ContDiffAt ℂ 2 σ (f z) := by
    rw [← h.map_section_center] at hσ
    exact hfc.eventually hσ
  filter_upwards [hf, hσ'] with z hz hz'
  exact h.contDiffAt_toChart_of hz hz'

end SectionedSubmersion

end Langlands.Analysis.AdaptedChart
