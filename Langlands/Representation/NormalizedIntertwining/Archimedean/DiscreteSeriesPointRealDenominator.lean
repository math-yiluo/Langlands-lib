import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointAdjacentDenominator
import Langlands.Representation.NormalizedIntertwining.Archimedean.IntertwiningMajorantIntegrabilityProof
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealDiscretePairTransfer

/-! # Adjacent inversion denominators for real discrete series -/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

/-- Adjacent discrete-series swaps over \(\mathbb R\) admit presentations whose
denominators depend only on the exchanged parameter difference. -/
abbrev RealDiscreteSeriesAdjacentRootPresentationStatement : Prop :=
  DiscreteSeriesAdjacentRootPresentationFor ℝ realParameterSystem

/-- The transferred real adjacent presentation and its scalar normalization both
have entire denominators in the exchanged parameter difference. -/
theorem discreteSeriesAdjacentRootPresentation_real :
    RealDiscreteSeriesAdjacentRootPresentationStatement := by
  intro a N B π hπ i j hij
  choose x d hparam hdisc _ using fun k => (hπ k).2
  obtain ⟨U, hU, hUden⟩ := real_singleParameterSwap_presentation
    intertwiningMajorantIntegrability.1 (realParameterSystem.selfDualMeasure a) B π d
    (fun k => ⟨(hπ k).1, hparam k⟩) hij.symm
  let ds (k : Fin B.length) : List realParameterSystem.Param := [d k]
  have hds : IsBlockParameters realParameterSystem π ds := hparam
  have htemp (k) (p) (hp : p ∈ ds k) : realParameterSystem.exponentRe p = 0 := by
    obtain rfl := List.mem_singleton.mp hp
    exact (hdisc k).1
  exact exists_normalized_adjacentPresentation_of_den hij hds hU
    (differentiable_realPairChartDenominator (d i) (d j)) hUden
    (realPairEpsilon_differentiable a)
    ((realNormalizingFactors_ne_zero_of_tempered _ ds 0 htemp).1 (by simp))

end Langlands.NormalizedIntertwining.Archimedean
