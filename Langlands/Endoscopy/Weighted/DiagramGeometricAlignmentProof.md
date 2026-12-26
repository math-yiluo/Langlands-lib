# Proof of the rational realization of the geometric centralizer comparisons

This module proves `DiagramGeometricAlignmentStatement` from
`Langlands.Endoscopy.Weighted.DiagramGeometricAlignment` as the theorem
`diagramGeometricAlignment`. The statement formulates, for the initial
unramified diagram, the passage in Waldspurger, *À propos du lemme
fondamental pondéré tordu*, §5.2, p. 148 and §5.4, p. 153, from geometric
comparisons of the pinned groups with the connected centralizers to
rational ones, in the torus coordinates of §5.3, pp. 150–151. Its
conventions are on the [paired statement page](DiagramGeometricAlignment.md).
The proof assembles four results whose proofs are in the modules named
below.

## The conditional theorem (`DiagramGeometricAlignment.of_statements`)

`of_statements` derives `DiagramGeometricAlignmentStatement` from four
propositions:

- `DiagramPinnedDescentStatement` (universe `0`), the descent of a pinned
  comparison in its inner class ([statement](DiagramPinnedDescent.md));
- `DiagramUnramifiedCoordinatesStatement`, which gives for every
  unramified diagram `Q` and reference coordinates `C` an element of
  `C.Comparison Q` ([statement](DiagramUnramifiedCoordinates.md));
- `DiagramUnramifiedDifferentialStatement`, which gives for every such
  comparison `P` an inverse differential `Differential P`
  ([statement](DiagramUnramifiedDifferential.md));
- `DiagramUnramifiedSplittingStatement`, which, when the coordinate twist
  and projection are those of the Lie diagram, gives charts and shows that
  every chart pair `U` satisfies `U.Realizes R` for every differential `R`
  ([statement](DiagramUnramifiedSplitting.md)).

Given the geometric comparisons `A : DiagramCentralizerComparisons Q L C n push`
and the five remaining hypotheses (quasi-splitness of `m.group`, the
rational chamber of `n`, `C.θ = L.T.θ`, `C.projection = L.T.π`, and
`push (S.inner y) = y` for all `y`), the proof proceeds as follows.

1. The coordinates statement applied to `Q` and `C` gives `P : C.Comparison Q`.
2. The differential statement applied to `P` gives `R : Differential P`.
3. `DiagramCentralizerComparisons.realize`, proved in the statement module
   from pinned descent, applied to `A` and the five hypotheses gives charts
   `U : DiagramUnramifiedCharts Q L C` together with a
   `DiagramUnramifiedAlignment U S`.
4. The second component of the splitting statement, applied to `R`, the
   twist and projection hypotheses and this same `U`, gives `U.Realizes R`.

The tuple `(P, R, U)` with these two facts is the conclusion. The charts in
step 3 are the ones built from the comparisons `A`, not those of the
splitting statement's existence part; the realization holds for them since
the splitting statement covers every chart pair.

## The theorem (`diagramGeometricAlignment`)

`diagramGeometricAlignment` applies `of_statements` to the Library's
proofs of the four propositions: `diagramPinnedDescent`
(module `Langlands.Endoscopy.Weighted.DiagramPinnedDescentProof`, at
universe `0`), `diagramUnramifiedCoordinates`
(`Langlands.Endoscopy.Weighted.DiagramUnramifiedCoordinatesProof`),
`diagramUnramifiedDifferential`
(`Langlands.Endoscopy.Weighted.DiagramUnramifiedDifferentialProof`) and
`diagramUnramifiedSplitting`
(`Langlands.Endoscopy.Weighted.DiagramUnramifiedSplittingProof`). The
theorem is universe polymorphic in the universe `v` of the twisted space.
