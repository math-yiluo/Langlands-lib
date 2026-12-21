import Langlands.Endoscopy.CoTempered.OuterDescent
import Langlands.Endoscopy.CoTempered.RawContinuationProof
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # The final reflection at zero from the punctured raw comparison -/

namespace Langlands.Endoscopy.CoTempered.MainDiagram
open Filter _root_.Topology

universe g r v v₀

section
variable {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The raw comparison with one common normalizer on a punctured neighborhood,
together with continuity at zero of both normalized composites, gives the
comparison of the normalized operators at zero. -/
theorem includeImage_comm_of_rawComparison {F : ℂ → Fiber.{g,r} G} (H : Charts F)
    (B : ∀ s, (F s).Bottom) (c : ℂ → ℂ)
    (hraw : ∀ᶠ s in 𝓝[≠] (0 : ℂ), (F s).RawComparison (B s) (c s) (c s))
    (hcont : ∀ f (l : Module.Dual ℂ (F 0).right.P₀.Sec),
      ContinuousAt (fun s =>
        l (H.bottom s (B s ((F s).left.includeImage (H.source s f))))) 0 ∧
      ContinuousAt (fun s =>
        l (H.bottom s ((F s).right.includeImage ((F s).maximal (H.source s f))))) 0)
    (f : (F 0).I.Sec) :
    B 0 ((F 0).left.includeImage f) = (F 0).right.includeImage ((F 0).maximal f) := by
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro l
  rw [map_sub, sub_eq_zero]
  obtain ⟨h₁, h₂⟩ := hcont f l
  have heq : (fun s => l (H.bottom s (B s ((F s).left.includeImage (H.source s f)))))
      =ᶠ[𝓝[≠] (0 : ℂ)]
      (fun s => l (H.bottom s ((F s).right.includeImage ((F s).maximal (H.source s f))))) := by
    filter_upwards [hraw] with s hs
    obtain ⟨J, J₀, hJ, hJ₀, hc⟩ := hs
    apply congrArg (fun y => l (H.bottom s y))
    rw [hJ₀, hc, hJ, map_smul]
  have h := tendsto_nhds_unique_of_eventuallyEq h₁.continuousWithinAt h₂.continuousWithinAt heq
  simpa only [H.bottom_zero, H.source_zero] using h

end

/-- The final-reflection comparison follows from the continuation of the raw
comparison. -/
theorem outerDescent_of_rawContinuation (h : RawContinuationStatement.{g,r,v,v₀}) :
    OuterDescentStatement.{g,r,v,v₀} := by
  intro G _ _ _ _ _ _ P M N D R hM _ _ _ _ _ _ μ _ ν ν₀ u₀ hu hμ hν₀ F H K B c hz hreg hmul
    hcont
  have key := includeImage_comm_of_rawComparison H B c
    (h R hM μ ν ν₀ u₀ hu hμ hν₀ F H K B c c hz hreg hmul) hcont
  refine ⟨key, fun eD eO he f => ?_⟩
  rw [key, he]

/-- The final-reflection comparison at the parameter zero: the normalized operator on the
finer induction, restricted along the inclusion of the maximal induction, is the normalized
operator for the maximal parabolic, together with the paired identity. -/
theorem outerDescent : OuterDescentStatement.{g,r,v,v₀} :=
  outerDescent_of_rawContinuation rawContinuation

end Langlands.Endoscopy.CoTempered.MainDiagram
