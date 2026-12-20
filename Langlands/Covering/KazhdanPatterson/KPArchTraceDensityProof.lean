import Langlands.Covering.KazhdanPatterson.KPArchTraceDensityStatement
import Langlands.Covering.KazhdanPatterson.KPLabelDistributionDensityProof

/-! # Weighted integrated traces as invariant distributions -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

namespace Langlands.KazhdanPatterson
open Langlands.Analysis Langlands.Archimedean Langlands.Geometry.Manifold MeasureTheory
open Langlands.Analysis.OperatorIdeals
open scoped Manifold ContDiff _root_.InnerProductSpace

/-- The multiplicity condition for the whole group follows immediately
from irreducibility. A nonzero finite-dimensional intertwiner is onto. -/
private theorem admissible_whole {G : Type} [Group G] [TopologicalSpace G]
    {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (σ : G →* (V →L[ℂ] V)) (hi : IsTopologicallyIrreducible σ) :
    Langlands.Archimedean.IsAdmissible σ ⊤ := by
  intro d τ _
  by_cases h : FiniteDimensional ℂ V
  · infer_instance
  have hz (T : intertwiners σ ⊤ d τ) : T.val = 0 := by
    have hinv (g : G) (v : V) (hv : v ∈ LinearMap.range T.val) :
        σ g v ∈ LinearMap.range T.val := by
      obtain ⟨x,rfl⟩ := hv
      exact ⟨_,T.property ⟨g,Subgroup.mem_top g⟩ x⟩
    rcases hi.2 _ (LinearMap.range T.val).closed_of_finiteDimensional hinv with h₀ | h₁
    · exact LinearMap.range_eq_bot.mp h₀
    · exact (h (FiniteDimensional.of_surjective T.val (LinearMap.range_eq_top.mp h₁))).elim
  have : Subsingleton (intertwiners σ ⊤ d τ) :=
    ⟨fun S T => Subtype.ext ((hz S).trans (hz T).symm)⟩
  infer_instance

/-- Trace continuity and conjugation invariance supply the distribution
hypotheses for taking the sum at a common central character. -/
theorem kpArchTraceDensity : KPArchTraceDensityStatement := by
  intro E _ _ _ G _ _ _ _ _ _ _ _ μ _ hG U ι D hD he hs
  refine kpLabelDistributionDensity E G μ hG ι D ?_ he hs
  intro i
  obtain ⟨c,V,nV,iV,cV,σ,hc,hu,hi,ht⟩ := hD i
  let π : IrreducibleUnitaryHilbertRepresentation.{0,0} G ⊤ := {
    Space := V
    action := σ
    continuous_action := hc
    unitary := hu
    irreducible := hi
    admissible := admissible_whole σ hi
  }
  have hact (f) : π.integratedAction 𝓘(ℝ, E) μ f =
      integratedManifoldTestAction 𝓘(ℝ, E) σ hc μ f := by
    apply ContinuousLinearMap.ext
    intro v
    rfl
  have htrace (f) : IsTraceClass (π.integratedAction 𝓘(ℝ, E) μ f) := by
    rw [hact]
    exact (ht f).1
  have hinv := (π.isHarishChandraInvariantEigendistribution_characterTraceLinear
    𝓘(ℝ, E) μ hG htrace).1
  have hval (f) : D i f = c * π.characterTraceLinear 𝓘(ℝ, E) μ htrace f := by
    rw [π.characterTraceLinear_apply 𝓘(ℝ, E) μ, hact]
    exact (ht f).2
  constructor
  · intro x L hL hsub
    obtain ⟨N,C,hC,hb⟩ := hinv.1 x L hL hsub
    refine ⟨N,‖c‖ * C, mul_nonneg (norm_nonneg _) hC, fun f hf => ?_⟩
    rw [hval, norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hb f hf) (norm_nonneg _)
  · intro g f
    rw [hval, hval, hinv.2]

end Langlands.KazhdanPatterson
