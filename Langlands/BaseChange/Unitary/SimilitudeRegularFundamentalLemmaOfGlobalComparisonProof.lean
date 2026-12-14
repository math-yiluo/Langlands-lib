import Langlands.BaseChange.Unitary.SimilitudeFieldRealization
import Langlands.BaseChange.Unitary.SimilitudeRegularSphericalDescentProof
import Langlands.BaseChange.Unitary.SimilitudeEllipticExtraction
import Langlands.BaseChange.Unitary.SimilitudeHyperspecialElementaryLevelsProof
import Langlands.BaseChange.Unitary.SimilitudeSectorLevels
import Langlands.BaseChange.Unitary.SimilitudeScalarIsolation
import Langlands.BaseChange.Unitary.SimilitudeSectorRecombination
import Langlands.BaseChange.Unitary.SimilitudeGlobalTraceInputsOfCutoff

namespace Langlands.BaseChange.Unitary

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 500000
set_option maxRecDepth 6000

/-- Use a realization of each field-case local datum to extract the elliptic
identity, then apply regular spherical descent across all ranks. -/
theorem unramifiedSimilitudeRegularFundamentalLemmaOfGlobalComparison {F : Type} [Field F] [CharZero F]
    [TopologicalSpace F] [ValuativeRel F] [IsNonarchimedeanLocalField F] :
    UnramifiedSimilitudeRegularFundamentalLemmaOfGlobalComparison (F := F) := by
  intro hreal hglobal _hunit hlocal
  refine similitudeRegularSphericalDescent (F := F) (fun n _ E h => (hlocal n E h).2.2) ?_
  intro n hn E hfield
  obtain ⟨k, M, L, B, fk, fm, fl, rb, nk, nm, nl, tr, tc, tr', am, qm, al, fd, ab, mb, st,
    D, ⟨C⟩⟩ := exists_similitudeRealizationCharts E hfield hreal
  obtain ⟨tests, count, geom, trace⟩ := hglobal k M L B n E.degree D
  obtain ⟨elem, replaceTrace, inputs⟩ := hlocal n E hfield
  obtain ⟨JF, JL, hσ, levels⟩ := similitudeHyperspecialElementaryMatchingAtFixedLevels E elem
  refine similitudeEllipticNormMatching_of_isolatedTracePairs D E C.α C.β C.e C.continuous
    C.continuous_symm C.scalar C.conjugation C.upperScalar C.generator inputs.1 tests.1 count geom ?_
  intro f φ hpair g δ hg _hnorm hadelic
  obtain ⟨A, hμ, hν, hf, hφ, a₀, ha₀, hs₀⟩ := exists_scalarIsolation D E C f φ g hg _ hadelic
  obtain ⟨r, s, hr, hs, ht⟩ := A.exists_sectorLevels C JF JL
  let A₂ := A.refineLevels r s ht
  obtain ⟨a, ha⟩ := exists_fixedRealCharts D A₂.U A₂.W
  have htrans := ha₀.transfer D A.U A.W ha rfl rfl hs₀
  refine ⟨⟨A₂, hμ, hν, hf, hφ, similitudeGlobalTraceInputsOfCutoff D A₂.d A₂.d' A₂.σ A₂.S
    A₂.U A₂.W A₂.f A₂.φ A₂.finiteMatch.retained.2.1 A₂.finiteMatch.cutoff, ?_⟩⟩
  refine A₂.trace_of_sectorPairs a ha.lower ha.upper htrans ?_
  exact fun p χ => A₂.exists_sectorPair C trace hμ hν replaceTrace JF JL hσ levels hr hs
    a ha.lower ha.upper f φ hpair hf hφ p χ

end Langlands.BaseChange.Unitary
