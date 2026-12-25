# Proof of the scalar tests of the marked diagram

The theorem `starFieldTests` proves `StarFieldTestsStatement` from the module
`Langlands.Endoscopy.CoTempered.StarFieldTests`, with the same universe
parameters. Mathematically it is the application of the equation (⋆) of
Corollary 6.5.2 of Atobe, Gan, Ichino, Kaletha, Mínguez and Shin,
*Local intertwining relations and co-tempered A-packets of classical groups*,
[arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3), pp. 118–119. In
that corollary, (LIR) for a highly non-tempered summand is equivalent to
(⋆). Section 7 supplies (⋆), first reducing to good parity by Lemma 7.1.1
(p. 119). The Lean proof combines implications that are hypotheses of the
statement, collected in `StarFieldTestLemmas`. It does not reprove any of
them.

## The degree inequality

`GoodPart.degree_lt_of_bad` concerns a pair `GoodPart p q` of one-block
presentations whose inducing parameter has a nonempty bad part. The block
multiset of `q.residual` is the good part of `p.residual`, by
`GoodPart.part`. The blocks of `p.residual` are those good blocks, each bad
block and its dual. A bad block `c` has dimension `B.C.dim c > 0`, so
`B.degree` gives `deg q.residual < deg p.residual`. Both presentations have
one general linear block, and it is the same block on the two sides
(`GoodPart.block`). Hence `balance` adds the same amount `2 · dim` on each
side, and the ambient degree also drops strictly: `deg y < deg x`.

## The main proof

Fix the data of the statement. The other names below refer to it.

1. *Field data.* `StarPresentationFieldStatement`, applied to the
   field, source, complete reducibility and tensor implications, gives two
   things. The first is Weil coordinates `StarWeilCoordinates T A.P.Label` at
   every marked occurrence in `starScope L G (A.domain _)` whose residual
   parameter has no bad part. The second is the source data at each
   in-range one-block presentation. `StarFieldStatement` gives
   `GroundCompatible A.M.models`, and `StarCatalogStatement` turns this into
   the block trace catalog. The equivalence `W ≃ A.P.Label` composed with
   the Weil coordinates gives `StarMarked.PureCoordinates W`, which is the
   form that `StarReductionStatement` uses.
2. *Packet input at the current key.* `InRange G x` gives `x.G = G` or
   `deg x.G < deg G`. In both cases `L.PacketInput G` restricts to
   `L.PacketInput x.G`, since smaller degrees stay smaller.
3. *Each inducing occurrence.* Fix `d`. The standard rows
   `StarOneDiagram.standard` (some `A.Rows N j₀`) and the deletion data
   `StarOneDiagram.deletion` are the inputs of the source part of step 1.
   They give `I : StarInducing p` and `Q : StarSource I S d` with
   `ExistenceInputs` for `Q`. For every `StarSelection` over `Q` they also
   give membership of its marked module in `A.domain`, `ExistenceInputs` for
   that module, and, if the bad part is nonempty, a `StarDeletion`.
4. *Good parameters.* If the bad part is zero, a selection's marked module
   lies in `starScope` (by `hx` and step 3), so step 1 gives its pure
   coordinates.
5. *Removal of the bad part.* If the bad part is nonempty, the
   `StarDeletion` of a selection supplies the removed parameters, the
   induction comparisons and the endpoint case of a `StarRemoval`. The
   standard range is a hypothesis, and semisimplicity comes from
   `CompleteReducibilityStatement`. For each good image `Z`,
   `degree_lt_of_bad` and `InRange.bound` give `deg Z.y < deg G`.
   `Z.ambientCo` gives co-temperedness, so `Z.y` is in range.
   `StarDeletion.domain` puts `Z` in the field domain, so `Z` lies in
   `starScope`, and step 4 applies to it because `Z.pure` says its residual
   parameter has no bad part.
6. *The equation.* `StarReductionStatement`, with the selection,
   existence, removal, gamma, induction, chain, scalar, good-block, value,
   mixed-action, one-block and summand implications, the catalog, the
   packet steps on `starScope`, the realization of `N` and steps 4 and 5,
   gives a selection `Y` over `Q` satisfying `Y.X.Equation`. This is (⋆).
7. *The marked diagram.* For this `Y`, step 3 gives domain membership and
   `ExistenceInputs`. So `StarOneDiagram.marked` gives
   `PacketSeries.AtKey Y.mark Y.paired`, which is the diagram input for the
   marked module and its own paired operator. `PacketSeries.selectedTest`
   takes this input, the packet input of step 2, `Normalized` and the
   multiplicity freeness of the inducing packet
   `(L.table G.extension).packet p.residual`. It returns a column
   `C : StarColumn Y.mark.hnt Y.paired` such that `Y.X.Equation` implies
   `StarTest C.maps`.
8. *The scalar test.* The paired map of `C.maps` is `Y.paired` by
   definition of `StarColumn.maps`. So `StarSelection.diagram` applied to
   `C.maps` and `rfl` gives `StarAt` at the occurrence `⟨d, Y.s⟩`, with key
   `Y.key`. In `StarAt`, the field `paired` identifies this map with the
   block operator `blockOp p T.one T.j p.flipAll` at that occurrence.
   Together with `StarTest C.maps` from step 7, this gives the witness
   `⟨Y.s, Y.X, Y.key, C.maps, …⟩` required by `HasStarTests` at `d`.
   `StarTest` consists of the specialization, the equation and a scalar
   `c`, the value at zero of `X.factors.ratio` (`ExtendsAtZero`), such
   that the paired map sends `vertical v` to `c • vertical (top v)`.
9. *The distinguished action.* The second part of
   `StarSummandStatement` takes multiplicity freeness of the ambient packet
   `(L.table G.extension).packet x` and a splitting `D`. With
   `HasStarTests` it gives `Distinguished p N D`.

The proof therefore uses the two multiplicity-free hypotheses in separate
places: freeness of the inducing packet in step 7, and freeness of the
ambient packet in step 9.
