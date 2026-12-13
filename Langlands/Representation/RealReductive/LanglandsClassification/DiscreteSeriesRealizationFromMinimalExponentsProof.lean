import Langlands.Representation.RealReductive.ChamberCoefficientExpansion
import Langlands.Representation.RealReductive.ClosedChamberGrowth
import Langlands.Representation.RealReductive.CoefficientLpSufficiency
import Langlands.Representation.RealReductive.AlgebraicSubquotientTheoremProof
import Langlands.Representation.RealReductive.LanglandsClassification.DiscreteSeriesRealizationFromMinimalExponentsStatement
import Langlands.Representation.RealReductive.LanglandsClassification.IrreducibleHilbertGlobalization
import Langlands.Representation.RealReductive.LanglandsClassification.StrictExponentSquareIntegrability
import Langlands.Representation.RealReductive.LanglandsClassification.DiscreteSeriesOfSquareIntegrableCoefficientsProof

/-! # Discrete-series realization from strict ordinary minimal exponents -/

set_option autoImplicit false
open MeasureTheory

namespace Langlands.RealReductive

universe u v w w'

/-- Strict positivity on the nonzero closed chamber for a single minimal pair
gives an irreducible discrete series with the prescribed Harish-Chandra module. -/
theorem discreteSeriesRealizationFromMinimalExponents
    {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
    [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup 𝔸 G) :
    DiscreteSeriesRealizationFromMinimalExponentsStatement.{u, v, w, w'} R := by
  intro hR hZ X hirr hadm L hL hstrict
  obtain ⟨π, ρ, dπ, h, hπ, hK, heq⟩ :=
    exists_hilbertGlobalization_of_algebraicSubquotient
      algebraicSubquotientTheorem.{u,v,w',0} R hR L hL X hirr
  let := R.t2Space
  let := R.locallyCompactSpace_zeroGroup
  let : MeasurableSpace R.zeroGroup := borel _
  let : BorelSpace R.zeroGroup := ⟨rfl⟩
  let μ : Measure R.zeroGroup := Measure.haar
  have hμ : μ.IsHaarMeasure := by unfold μ; infer_instance
  refine discreteSeriesOfSquareIntegrableCoefficients.{u,v,w,w',v} R hR hZ μ hμ
    X hirr hadm π ρ dπ h heq
    (memLp_coefficient_of_chamber_bound hR X hirr hadm L hL hstrict h hπ hK heq μ ?_)
  intro f hf hz hk
  obtain ⟨E, hch, hfin⟩ := L.opposite.exists_chamberCoefficientExpansion hL hR hz hk
  have hg := L.opposite.growthCriterion hL hR hz hk hch hfin
  refine ⟨E, hch, hfin, hg, fun hneg => ?_⟩
  have hLp := CoefficientExpansion.memLp_of_strict_leadingExponents (P := L.opposite) hR hL hf hfin hg
    (p := 2) (by norm_num) μ hμ (by simpa using hneg)
  simpa using hLp

end Langlands.RealReductive
