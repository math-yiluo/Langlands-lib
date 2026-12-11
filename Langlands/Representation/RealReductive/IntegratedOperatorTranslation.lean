import Langlands.Representation.RealReductive.IntegratedOperator
import Langlands.Representation.RealReductive.Bridge.BasicLineTrace
import Langlands.Analysis.OperatorTraceProof

/-!
# Translation of integrated traces by scalar elements

If an element `z` of the integration subgroup acts by a scalar `c₀` and the measure is left
invariant, the left translate `g ↦ f(z⁻¹ g)` has integrated operator `c₀` times that of `f`,
hence trace `c₀ c`. The module also imports the uniqueness of the trace in `HasTraceOn`
(`HasTraceOn.unique`), which is used together with this translation rule.
-/

noncomputable section

open MeasureTheory
open Langlands.Analysis.OperatorIdeals

set_option autoImplicit false

namespace Langlands.RealReductive

variable {G : Type*} [Group G] [TopologicalSpace G]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  {π : G →* (V →L[ℂ] V)} {H : Subgroup G} [MeasurableSpace H] [BorelSpace H]
  {μ : Measure H} {f : G → ℂ}

/-- If `z ∈ H` acts by the scalar `c₀` and `μ` is left invariant, the left translate
`g ↦ f(z⁻¹ g)` has trace `c₀ c` when `f` has trace `c`. -/
theorem HasTraceOn.mul_left_translate [IsTopologicalGroup G] [μ.IsMulLeftInvariant] {c : ℂ}
    (h : HasTraceOn π H μ f c) (z : H) (c₀ : ℂ) (hz : ∀ x : V, π (z : G) x = c₀ • x) :
    HasTraceOn π H μ (fun g => f ((z : G)⁻¹ * g)) (c₀ * c) := by
  obtain ⟨T, hT, hc, hI⟩ := h
  refine ⟨c₀ • T, isTraceClass_smul c₀ T hT, ?_, fun x => ?_⟩
  · rw [operatorTrace_smul c₀ T hT, hc]
  obtain ⟨hint, hx⟩ := hI x
  let F : H → V := fun h => f (h : G) • π (h : G) x
  have hfun : (fun h : H => f ((z : G)⁻¹ * (h : G)) • π (h : G) x) =
      fun h : H => c₀ • F (z⁻¹ * h) := by
    funext h
    have hh : (h : G) = (z : G) * ((z⁻¹ * h : H) : G) := by simp
    change f ((z : G)⁻¹ * (h : G)) • π (h : G) x =
      c₀ • (f ((z⁻¹ * h : H) : G) • π ((z⁻¹ * h : H) : G) x)
    have hπ : π (h : G) x = c₀ • π ((z⁻¹ * h : H) : G) x := by
      conv_lhs => rw [hh, map_mul]
      exact hz _
    rw [hπ, smul_comm]
    rfl
  refine ⟨?_, ?_⟩
  · change Integrable (fun h : H => f ((z : G)⁻¹ * (h : G)) • π (h : G) x) μ
    rw [hfun]
    exact (hint.comp_mul_left z⁻¹).smul c₀
  · change (c₀ • T) x = ∫ h : H, f ((z : G)⁻¹ * (h : G)) • π (h : G) x ∂μ
    rw [hfun, integral_smul, integral_mul_left_eq_self F z⁻¹, smul_apply,
      hx]

end Langlands.RealReductive
