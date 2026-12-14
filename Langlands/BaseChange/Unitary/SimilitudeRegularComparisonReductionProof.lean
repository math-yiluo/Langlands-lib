import Langlands.BaseChange.Unitary.SimilitudeRegularComparisonReduction
import Langlands.BaseChange.Unitary.SimilitudeRegularSphericalDescentProof
import Langlands.BaseChange.Unitary.SimilitudeEllipticExtraction
import Langlands.BaseChange.Unitary.SimilitudeHyperspecialElementaryLevelsProof

namespace Langlands.BaseChange.Unitary

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000

/-- Use a realization of each field-case local datum to extract the elliptic
identity, then apply regular spherical descent across all ranks. -/
theorem similitudeRegularComparisonReduction {F : Type} [Field F] [CharZero F]
    [TopologicalSpace F] [ValuativeRel F] [IsNonarchimedeanLocalField F] :
    SimilitudeRegularComparisonReduction (F := F) := by
  intro aux hreal hglobal hunit hlocal
  refine similitudeRegularSphericalDescent (F := F) (fun n _ E h => (hlocal n E h).2.2) ?_
  intro n hn E hfield
  obtain ⟨k, M, L, B, fk, fm, fl, rb, nk, nm, nl, tr, tc, tr', am, qm, al, fd, ab, mb, st,
    D, ⟨C⟩⟩ := exists_similitudeRealizationCharts E hfield hreal
  obtain ⟨tests, count, geom, trace⟩ := hglobal k M L B n E.degree D
  obtain ⟨elem, replaceTrace, inputs⟩ := hlocal n E hfield
  obtain ⟨JF, JL, hσ, levels⟩ := similitudeHyperspecialElementaryMatchingAtFixedLevels E elem
  obtain ⟨isolate, expand⟩ := aux k M L B n E D C
  refine similitudeEllipticNormMatching_of_isolatedTracePairs D E C.α C.β C.e C.continuous
    C.continuous_symm C.scalar C.conjugation C.upperScalar C.generator inputs.1 tests.1 count geom ?_
  intro f φ hpair g δ hg hnorm hadelic
  obtain ⟨A, hμ, hν, hf, hφ⟩ := isolate hfield tests hunit f φ hpair g δ hg hnorm hadelic
  obtain ⟨I, P, _, hF, hL⟩ := expand hfield tests JF JL hσ levels g A hμ hν f φ
    (Hecke.TestFunction.biInvariant_antitone levels.1 levels.1 hpair.1)
    (Hecke.TestFunction.biInvariant_antitone levels.2.1 levels.2.1 hpair.2.1) hf hφ
  exact ⟨SimilitudeIsolatingTests.toIsolatedTracePair D E trace replaceTrace (C.comparison D E)
    A f φ hpair hμ hν hf hφ P hF hL⟩

end Langlands.BaseChange.Unitary
