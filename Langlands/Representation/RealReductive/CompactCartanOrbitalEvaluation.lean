import Langlands.Analysis.QuadraticDilationProof
import Langlands.Analysis.QuadraticStationaryPhase
import Langlands.Representation.RealReductive.LocalizedWeylIntegration
import Langlands.Representation.RealReductive.SchwartzCompactApproximationAtOne
import Langlands.Representation.RealReductive.LocalCartanOrbitalContinuityProof
import Langlands.Representation.RealReductive.ConnectedWeylIntegration
import Langlands.Representation.RealReductive.ExponentialHaarPullback
import Langlands.Analysis.ReflectionGaussianProof
import Langlands.Representation.RealReductive.CompactCartanWeight
import Langlands.Representation.RealReductive.CompactCartanAmplitude
import Langlands.Representation.RealReductive.CompactCartanOrbitalEvaluationStatement

/-! # Evaluation of the compact orbital integral by the quadratic comparison -/

set_option autoImplicit false
noncomputable section

namespace Langlands.RealReductive

open Langlands.Analysis RealReductiveGroup MeasureTheory MeasureTheory.Measure Filter
open scoped ContDiff _root_.Topology

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)

private local instance lieMeasurable (R : RealReductiveGroup A G) : MeasurableSpace R.lieAlgebra :=
  borel _
private local instance lieBorel (R : RealReductiveGroup A G) : BorelSpace R.lieAlgebra := ⟨rfl⟩

set_option maxHeartbeats 1600000 in
/-- The nonzero coefficient is a ratio of two phase constants, with both
measures and the choice of Cartan window fixed before the test function. -/
theorem compactCartanOrbitalEvaluation :
    CompactCartanOrbitalEvaluationStatement R := by
  intro hI h₀ hG 𝔱 ht Δ L hΔ hL hm m b μ hμ
  have hm' := b.measurable_eq
  subst m
  obtain ⟨r,H,hh,i,rfl,hr⟩ := R.exists_weylCartanFamily_of_compact hI h₀ ht
  obtain ⟨hdim,W,κ,hW,hW0,hWi,hκ,hreg⟩ := R.exists_compactCartanWeight hI h₀ ht hΔ hL hm
  have hD : compactPhaseDomain Δ L W κ ∈ 𝓝 0 :=
    (eventually_compactPhaseProduct_eq_zero ht hΔ hm).and hreg
  have he := (_root_.Topology.IsEmbedding.subtypeVal (p := fun X => X ∈ H i)).isInducing
  rw [he.nhds_eq_comap] at hD
  obtain ⟨U,hU,hsub⟩ := mem_comap.mp hD
  let D (j : Fin r) : Set (H j) := (fun X : H j => (X : R.lieAlgebra)) ⁻¹' U
  have hD' (j : Fin r) : D j ∈ 𝓝 0 :=
    (continuous_subtype_val.tendsto (0 : H j)) hU
  obtain ⟨η,hη,hηr,ν,hc,hprob⟩ := R.exists_weylCartanMeasures hI hh μ
  obtain ⟨q,hq⟩ := exists_quadraticWeylFormula (connectedWeylIntegration R)
    (exponentialHaarPullback R) (localCartanOrbitalContinuity R) hI h₀ hh μ η ν hc
    (show R.IsNormalizedPhaseWeight W from ⟨hW,hW0,hWi⟩) D hD'
  have := hprob i ht
  have := q.cartanHaar i
  obtain ⟨c,hc0,hlim⟩ := compactWeylAmplitude_limit quadraticStationaryPhase reflectionGaussian hI h₀ ht hΔ hL hm
    (hc i) hκ (q.smooth i) (q.compact i) (q.germ i) ((hq i).trans hsub) (q.τ i)
  obtain ⟨k,hk,hgroup⟩ := q.limit quadraticStationaryPhase quadraticDilationEstimate
  refine ⟨k / c, div_ne_zero hk hc0, ?_⟩
  intro d f hf hv E hE he
  obtain ⟨g,hg',hl',h1⟩ := schwartzCompactApproximationAtOne R d _ hf
  obtain ⟨hint,hcartan⟩ := hlim f hf.1.continuous E hE he
  obtain ⟨hi,hsum⟩ := q.reduce_to_single i hh.1 hr hc hv hint
  have htend := hgroup _ hdim d _ hf g hg' hl' h1 hi
  rw [hsum] at htend
  have h := tendsto_nhds_unique hcartan htend
  rw [div_mul_eq_mul_div, eq_div_iff hc0, mul_comm _ c]
  exact h

end Langlands.RealReductive
