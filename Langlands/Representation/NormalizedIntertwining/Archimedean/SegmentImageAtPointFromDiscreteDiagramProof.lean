import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesHolomorphyProof
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealSingletonNormalizedCocycle
import Langlands.Representation.NormalizedIntertwining.Archimedean.RefinedIntertwiningAtPointProof
import Langlands.Representation.NormalizedIntertwining.Archimedean.SegmentImageAtPointFromDiscreteDiagram
import Langlands.Representation.NormalizedIntertwining.Archimedean.SegmentImageAtPointReductionProof
import Langlands.Representation.NormalizedIntertwining.Archimedean.SegmentQuotientExistenceProof

/-! # Proof of the image inclusion from the discrete-series point diagram -/

namespace Langlands.NormalizedIntertwining.Archimedean

/-- The discrete-series §I.8 point diagram suffices for the image inclusion
of §I.11 (ii) over both archimedean fields. -/
theorem segmentImageAtPointFromDiscreteDiagram : SegmentImageAtPointFromDiscreteDiagramStatement :=
  fun hD =>
    ⟨segmentImageAtPointFor_of_cocycle_inputs (fun _ hx => hx.1)
        (fun a _ _ _ hπ _ _ hlen => realNormalizedCocycleAt_of_lengthAdditive hπ a hlen)
        realDiscreteSeriesNormalizedCocycle
        (fun a N B π hπ σ s hs => (temperedHolomorphy.1 a N B π hπ σ s hs).1)
        discreteSeriesHolomorphy.1 hD.1 segmentQuotientExistence.1 refinedIntertwiningAtPoint.1,
      segmentImageAtPointFor_of_cocycle_inputs (fun _ hx => hx)
        (fun a _ _ _ hπ _ _ hlen => complexNormalizedCocycleAt_of_lengthAdditive hπ a hlen)
        ComplexAdjacent.discreteSeriesNormalizedCocycle_complex
        (fun a N B π hπ σ s hs => (temperedHolomorphy.2 a N B π hπ σ s hs).1)
        discreteSeriesHolomorphy.2 hD.2 segmentQuotientExistence.2 refinedIntertwiningAtPoint.2⟩

end Langlands.NormalizedIntertwining.Archimedean
