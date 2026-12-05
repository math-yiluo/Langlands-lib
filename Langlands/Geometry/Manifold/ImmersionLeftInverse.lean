import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Module.ContinuousInverse
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Local left inverses of analytic immersions -/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

namespace Langlands.Geometry.Manifold

variable {𝕜 : Type*} [RCLike 𝕜]
  {E F : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  {M N : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(𝕜, E) ω M]
  [TopologicalSpace N] [ChartedSpace F N]

/-- An analytic map between analytic manifolds without boundary, modelled on finite-dimensional
spaces, whose differential at `x` is injective has an analytic left inverse near `x`: a map `g`,
analytic at `f x`, with `g (f y) = y` for all `y` near `x`. -/
theorem exists_contMDiffAt_leftInverse_of_mfderiv_injective {f : M → N} {x : M}
    (hf : ContMDiffAt 𝓘(𝕜, E) 𝓘(𝕜, F) ω f x)
    (hfi : Function.Injective (mfderiv 𝓘(𝕜, E) 𝓘(𝕜, F) f x)) :
    ∃ g : N → M, ContMDiffAt 𝓘(𝕜, F) 𝓘(𝕜, E) ω g (f x) ∧ ∀ᶠ y in 𝓝 x, g (f y) = y := by
  have : CompleteSpace E := FiniteDimensional.complete 𝕜 E
  let e := extChartAt 𝓘(𝕜, E) x
  let e' := extChartAt 𝓘(𝕜, F) (f x)
  let φ := writtenInExtChartAt 𝓘(𝕜, E) 𝓘(𝕜, F) x f
  have hφ : ContDiffAt 𝕜 ω φ (e x) := by
    have h := (contMDiffAt_iff.mp hf).2
    rwa [modelWithCornersSelf_coe, range_id, contDiffWithinAt_univ] at h
  have hmd : MDifferentiableAt 𝓘(𝕜, E) 𝓘(𝕜, F) f x := hf.mdifferentiableAt (by simp)
  let A := fderiv 𝕜 φ (e x)
  have hA : HasFDerivAt φ A (e x) := (hφ.differentiableAt (by simp)).hasFDerivAt
  have hAi : Function.Injective A := by
    have h := hmd.mfderiv
    rw [modelWithCornersSelf_coe, range_id, fderivWithin_univ] at h
    intro u v huv
    apply hfi
    rw [h]
    show (tangentSpaceCastModel 𝓘(𝕜, F) (f x)).symm (A u) =
      (tangentSpaceCastModel 𝓘(𝕜, F) (f x)).symm (A v)
    rw [huv]
  obtain ⟨L, hL⟩ := ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional hAi
  have hLA : L.comp A = ((ContinuousLinearEquiv.refl 𝕜 E : E ≃L[𝕜] E) : E →L[𝕜] E) :=
    ContinuousLinearMap.ext fun u => hL u
  have hψ : ContDiffAt 𝕜 ω (L ∘ φ) (e x) := L.contDiff.contDiffAt.comp _ hφ
  have hψ' : HasFDerivAt (L ∘ φ)
      ((ContinuousLinearEquiv.refl 𝕜 E : E ≃L[𝕜] E) : E →L[𝕜] E) (e x) := by
    have h := L.hasFDerivAt.comp (e x) hA
    rwa [hLA] at h
  have hn : (ω : WithTop ℕ∞) ≠ 0 := by simp
  let h := hψ.localInverse hψ' hn
  have hh : ContDiffAt 𝕜 ω h ((L ∘ φ) (e x)) := hψ.to_localInverse hψ' hn
  have hhx : h ((L ∘ φ) (e x)) = e x := hψ.localInverse_apply_image hψ' hn
  have hleft : ∀ᶠ z in 𝓝 (e x), h ((L ∘ φ) z) = z :=
    (hψ.hasStrictFDerivAt' hψ' hn).eventually_left_inverse
  have hφx : (L ∘ φ) (e x) = L (e' (f x)) := by
    simp only [Function.comp_apply, φ, writtenInExtChartAt, e, e', extChartAt_to_inv]
  refine ⟨e.symm ∘ (h ∘ L) ∘ e', ?_, ?_⟩
  · have h1 : ContMDiffAt 𝓘(𝕜, F) 𝓘(𝕜, F) ω e' (f x) := contMDiffAt_extChartAt
    have h2 : ContMDiffAt 𝓘(𝕜, F) 𝓘(𝕜, E) ω (h ∘ L) (e' (f x)) := by
      rw [contMDiffAt_iff_contDiffAt]
      rw [hφx] at hh
      exact hh.comp _ L.contDiff.contDiffAt
    have h3 : ContMDiffAt 𝓘(𝕜, E) 𝓘(𝕜, E) ω e.symm (e x) := by
      have h := contMDiffWithinAt_extChartAt_symm_range (I := 𝓘(𝕜, E)) (n := ω) x
        (mem_extChartAt_target x)
      rwa [modelWithCornersSelf_coe, range_id, contMDiffWithinAt_univ] at h
    have h4 : ((h ∘ L) ∘ e') (f x) = e x := by
      rw [← hhx, hφx]
      rfl
    exact ContMDiffAt.comp (f x) (h4 ▸ h3) (h2.comp (f x) h1)
  · have hsrc : ∀ᶠ y in 𝓝 x, y ∈ e.source := extChartAt_source_mem_nhds x
    have hlim : ∀ᶠ y in 𝓝 x, h ((L ∘ φ) (e y)) = e y :=
      (continuousAt_extChartAt x).eventually hleft
    filter_upwards [hsrc, hlim] with y hy hy'
    have hφy : (L ∘ φ) (e y) = L (e' (f y)) := by
      simp only [Function.comp_apply, φ, writtenInExtChartAt, e, e', e.left_inv hy]
    simp only [Function.comp_apply]
    rw [← hφy, hy', e.left_inv hy]

end Langlands.Geometry.Manifold
