# Proof of the scalar application from the induction and diagram models

This module proves `ScalarAssemblyStatement` of
`Langlands.Endoscopy.CoTempered.ScalarAssembly`, the scalar part of the
argument for Theorem 1.10.5(2) of Atobe, Gan, Ichino, Kaletha, Mínguez and
Shin, *Local intertwining relations and co-tempered A-packets of classical
groups*, arXiv:2410.13504v3. The proof follows the reductions of §§6–7 of
that paper as the Library states them.

## The conditional assembly

`scalarAssemblyOf` derives `ScalarAssemblyStatement` from six hypotheses:
`AubertRestrictionStatement`, `SwapGeometryStatement`, `StarTestsStatement`
together with `StarLemmas`, `PacketChartsStatement` and
`ScalarReductionStatement`.

For any row in range use its degree bound to take the corresponding
source of the assigned Aubert family. For every parabolic, `swap` in
`ScalarModels` supplies the induction comparison. `SwapGeometryStatement`
gives multiplicity-freeness on the row and uses all these comparisons to
give `DualInduction`. The private lemma `compatibleAt` then gives
compatibility of the packet. At the specified group this uses the second
part of `AubertRestrictionStatement` and the packet input. In strictly
smaller degree the local relation in the packet input already includes
compatibility. Destructing the key in this argument identifies the table
and its operators with those of the group in question.

Apply `ScalarReductionStatement` at the top row, using its dual induction.
For the tower hypothesis use `PacketChartsStatement` with `DiagramStages`
as the tests. Its hypotheses on the rows follow from the compatibility and
multiplicity-freeness just proved and the two operator identities in
`normalized`. At a one-block parabolic take the particular realized counts
and splitting required by the tower argument. `StarTestsStatement`, applied
to `StarLemmas` and to the `StarStage` supplied by `diagram`, yields the
tests on those counts. Feed these together with the reflection comparison
from `swap` to the last part of `SwapGeometryStatement` to obtain the
required `DiagramStages` on that splitting. This supplies the towers and
hence the scalar equation for the original self-maps.

## The unconditional theorem

`scalarAssembly` proves `ScalarAssemblyStatement` at all universe levels.
It applies `scalarAssemblyOf` to the following proved Library results:

| Hypothesis | Proof | Module |
| --- | --- | --- |
| `AubertRestrictionStatement` | `aubertRestriction` | `Langlands.Endoscopy.CoTempered.AubertRestrictionProof` |
| `SwapGeometryStatement` | `swapGeometry` | `Langlands.Endoscopy.CoTempered.SwapGeometryProof` |
| `StarTestsStatement` | `starTests` | `Langlands.Endoscopy.CoTempered.StarTestsProof` |
| `StarLemmas` | `starLemmas` | `Langlands.Endoscopy.CoTempered.StarLemmasProof` |
| `PacketChartsStatement` | `packetCharts` | `Langlands.Endoscopy.CoTempered.PacketChartsProof` |
| `ScalarReductionStatement` | `scalarReduction` | `Langlands.Endoscopy.CoTempered.ScalarReductionProof` |

Each of these results is universe polymorphic. The application gives the
universe levels of `scalarAssemblyOf` explicitly, so that each argument is
elaborated against a type with no universe metavariables. The universe
levels of the hypotheses are those required by `scalarAssemblyOf`: for
example the packet tables carry the level `max g r` and the towers of
`ScalarReductionStatement` the level `max g ((max g r)+1)`.

The theorem keeps every hypothesis of `ScalarAssemblyStatement`: the
packet, tempered and pairing inputs, the assigned Aubert family, the packet
coordinates and the `ScalarModels`. It does not construct these analytic
models from the packet axioms, and the distributional consequence of the
scalar relation requires a further trace argument.
