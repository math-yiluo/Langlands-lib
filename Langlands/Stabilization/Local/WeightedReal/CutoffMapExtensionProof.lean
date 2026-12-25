import Langlands.Stabilization.Local.WeightedReal.CutoffMapExtension
import Langlands.Stabilization.Local.WeightedReal.CutoffExtensionProof

/-! # Extending a map into a closed subspace of a product

This file proves `CutoffMapExtensionStatement`, the extension step at the
end of the proof of MW V.1.2. The almost compact extension is assembled
coordinatewise from the cutoff formula, lifted through the closed
embedding, and compared with every other extension by density of compact
tests (`denseRange_includeCompactTest`).
-/

noncomputable section

open Langlands.Analysis
open scoped Manifold ContDiff

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

/-- Extension by the coordinatewise cutoff formula in MW V.1.2. -/
theorem cutoffMapExtension
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (X : Type*) [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
    (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (A : Type*) [TopologicalSpace A] [T2Space A] [SecondCountableTopology A]
    [ChartedSpace V A] [IsManifold 𝓘(ℝ, V) ∞ A]
    (H : X → A) (hH : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ H)
    (B Z Q : Type*) [AddCommGroup Z] [Module ℂ Z] [TopologicalSpace Z]
    [AddCommGroup Q] [Module ℂ Q] [TopologicalSpace Q] [T2Space Q]
    (e : Z →ₗ[ℂ] (B → Q))
    (T : ManifoldTestFunction 𝓘(ℝ, E) X →ₗ[ℂ] Z) :
    CutoffMapExtensionStatement E X V A H hH B Z Q e T := by
  let := testTopology E X
  let := almostCompactTopology E V H
  intro he ht hloc
  have hd := denseRange_includeCompactTest E V hH
  have hcut : Continuous (cutoffFamily E V H) := continuous_induced_dom
  -- Each coordinate of the cutoff formula is continuous on almost compact tests.
  have hc (i : B) (b : ManifoldTestFunction 𝓘(ℝ, V) A) :
      Continuous (fun f => e (T (cutoffFamily E V H f b)) i) :=
    (continuous_apply i).comp ((he.continuous.comp ht).comp ((continuous_apply b).comp hcut))
  constructor
  · choose b hb using hloc
    -- The coordinatewise formula, with the cutoff `b i` in coordinate `i`.
    let F : almostCompact E V H →ₗ[ℂ] B → Q := LinearMap.pi fun i =>
      (LinearMap.proj i).comp ((e.comp T).comp
        ((LinearMap.proj (b i)).comp (cutoffFamily E V H)))
    have hF : Continuous F := continuous_pi fun i => hc i (b i)
    have hinc (f) : F (includeCompactTest E V hH f) = e (T f) := funext fun i => hb i f
    -- `F` lands in the closed range of `e`, since it does so on a dense set.
    have hr : ∀ f, F f ∈ Set.range e := by
      apply isClosed_property hd (p := fun f => F f ∈ Set.range e)
        (he.isClosed_range.preimage hF)
      exact fun f => ⟨T f, (hinc f).symm⟩
    choose g hg using hr
    have hi := he.isEmbedding.injective
    -- The pointwise lift of `F` through `e` is linear by injectivity of `e`.
    let L : almostCompact E V H →ₗ[ℂ] Z :=
      { toFun := g
        map_add' := by
          intro f f'
          apply hi
          rw [map_add, hg, hg, hg, map_add]
        map_smul' := by
          intro r f
          apply hi
          rw [map_smul, hg, hg, map_smul]
          rfl }
    have hL : Continuous L := he.isInducing.continuous_iff.mpr (by
      rw [show e ∘ ⇑L = ⇑F from funext hg]
      exact hF)
    have hres : L.comp (includeCompactTest E V hH) = T :=
      LinearMap.ext fun f => hi ((hg _).trans (hinc f))
    refine ⟨L, ⟨hL, hres⟩, ?_⟩
    rintro L' ⟨hc', hres'⟩
    have hh : e ∘ ⇑L' = e ∘ ⇑L := hd.equalizer
      (he.continuous.comp hc') (he.continuous.comp hL)
      (funext fun f => congrArg e (LinearMap.congr_fun (hres'.trans hres.symm) f))
    exact LinearMap.ext fun f => hi (congrFun hh f)
  · -- The formula for an arbitrary preserving cutoff, by density in one coordinate.
    intro L hL hres i b hb f
    exact congrFun (hd.equalizer
      ((continuous_apply i).comp (he.continuous.comp hL)) (hc i b)
      (funext fun y => (congrArg (fun z => e z i) (LinearMap.congr_fun hres y)).trans
        (hb y).symm)) f

end Langlands.Stabilization.Local.WeightedReal
