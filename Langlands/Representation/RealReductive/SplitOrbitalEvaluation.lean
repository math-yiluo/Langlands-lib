import Langlands.Analysis.QuadraticDilationProof
import Langlands.Analysis.QuadraticStationaryPhase
import Langlands.Representation.RealReductive.LocalizedWeylIntegration
import Langlands.Representation.RealReductive.SchwartzCompactApproximationAtOne
import Langlands.Representation.RealReductive.LocalCartanOrbitalContinuityProof
import Langlands.Representation.RealReductive.ConnectedWeylIntegration
import Langlands.Representation.RealReductive.ExponentialHaarPullback
import Langlands.Representation.RealReductive.ConnectedWeylMeasures
import Langlands.Representation.RealReductive.SplitOrbitalEvaluationStatement

/-! # Evaluation at one with only split orbital terms -/

set_option autoImplicit false
noncomputable section

namespace Langlands.RealReductive

open Langlands.Analysis RealReductiveGroup MeasureTheory MeasureTheory.Measure

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

universe u v

/-- On a connected full group without compact Cartans, vanishing of the
split orbital integrals forces the test value at one to vanish. -/
theorem splitOrbitalEvaluation
    {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (R : RealReductiveGroup A G) :
    SplitOrbitalEvaluationStatement R := by
  intro hI h₀ hG hnc d f hf hv
  have := R.locallyCompactSpace_zeroGroup
  obtain ⟨r,H,hh,hr⟩ := R.exists_weylCartanFamily_of_no_compact hI h₀ hnc
  let μ : Measure R.zeroGroup := haar
  have : μ.IsHaarMeasure := inferInstanceAs (IsHaarMeasure (haar : Measure R.zeroGroup))
  obtain ⟨η,hη,hηr,ν,hc,_⟩ := R.exists_weylCartanMeasures hI hh μ
  obtain ⟨q,_⟩ := exists_quadraticWeylFormula (connectedWeylIntegration R)
    (exponentialHaarPullback R) (localCartanOrbitalContinuity R) hI h₀ hh μ η ν hc
    isNormalizedPhaseWeight_one (fun _ => Set.univ) (fun _ => Filter.univ_mem)
  obtain ⟨g,hg,hlim,h1⟩ := schwartzCompactApproximationAtOne R d f hf
  exact q.zero_of_split quadraticStationaryPhase quadraticDilationEstimate hh.1 hr hc hf hv hg hlim h1

end Langlands.RealReductive
