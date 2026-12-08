import Langlands.Representation.NormalizedIntertwining.Archimedean.RealStandardAdjacentHolomorphy
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealNormalizedModelTransfer
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealTemperedHolomorphyReduction
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealUnnormalizedPresentationExistence

/-! Assembly of adjacent holomorphy and the closed-cone result for real discrete series. -/

noncomputable section

open scoped Manifold ContDiff Matrix.Norms.Operator TensorProduct

namespace Langlands.NormalizedIntertwining.Archimedean

open GeneralLinear Langlands.Archimedean Langlands.LocalFactor.Archimedean LeviTensor

set_option backward.isDefEq.respectTransparency false

/-- The normalized holomorphy and nonvanishing assertion for real discrete-series blocks. -/
def RealDiscreteSeriesHolomorphyStatement : Prop :=
  TemperedHolomorphyForBlocks ℝ realParameterSystem
    (fun _ b => ∃ t, IsDiscreteSeriesBlock realParameterSystem b t)

/-- Transfer the adjacent result from the canonical real standard modules to the prescribed
real discrete-series blocks. -/
theorem realDiscreteAdjacentHolomorphy_of_unnormalized (hex : UnnormalizedPresentationExistenceFor ℝ) :
    RealDiscreteAdjacentHolomorphy := by
  intro a N B δ hδ i j hij s hs
  have hdata (l : Fin B.length) : ∃ x : RealBlock,
      IsRealLanglandsParameter (δ l) [x] ∧ IsRealUnitaryDiscreteBlock x := by
    obtain ⟨_, x, hpar, hdisc, _⟩ := (hδ l).2
    exact ⟨x, hpar, hdisc⟩
  choose x hpar hdisc using hdata
  have hr (l : Fin B.length) : (x l).rank = B.size l := by
    rw [← RealCartanBlockLayout.realRank_singleton]
    exact (hpar l).1
  let π := realStandardSingletonBlocks B x
  have hπ (l : Fin B.length) : (π l).IsIrreducibleAdmissible := by
    change (realStandardBlock (B.size l) [x l]).IsIrreducibleAdmissible
    rw [← hr l]
    exact isIrreducibleAdmissible_realStandardBlock_singleton (x l)
  choose E hE using fun l => exists_blockEquiv (δ l) (x l) (hδ l).1 (hpar l)
  exact realNormalizedHolomorphyTransfer hex a N B π δ hπ (fun l => (hδ l).1) E
    (fun l k v => (hE l).map_realStandardRep k v)
    (fun l X v => (hE l).map_realStandardLie (1 ⊗ₜ X) v)
    (Equiv.swap i j) s (realStandardAdjacentHolomorphy hex a N B x hr hdisc i j hij s hs)

/-- The closed-cone real discrete-series theorem, given the normalized cocycle. -/
theorem realDiscreteSeriesHolomorphy (hcoc : NormalizedCocycleFor ℝ realParameterSystem) :
    RealDiscreteSeriesHolomorphyStatement :=
  realDiscreteSeriesHolomorphy_of_adjacent hcoc
    (realTemperedNormalizedPresentationExistence_of_unnormalized realUnnormalizedPresentationExistence)
    (realDiscreteAdjacentHolomorphy_of_unnormalized realUnnormalizedPresentationExistence)

/-- Combining the real discrete-series theorem with the pointwise refinement and the complex
result gives the full archimedean closed-cone theorem. -/
theorem temperedHolomorphyStatement_of_cocycle_of_refinement
    (hcoc : NormalizedCocycleStatement) (href : RefinedIntertwiningAtPointStatement) :
    TemperedHolomorphyStatement :=
  temperedHolomorphyStatement_of_realDiscreteAdjacent hcoc realUnnormalizedPresentationExistence
    (realDiscreteAdjacentHolomorphy_of_unnormalized realUnnormalizedPresentationExistence) href

end Langlands.NormalizedIntertwining.Archimedean
