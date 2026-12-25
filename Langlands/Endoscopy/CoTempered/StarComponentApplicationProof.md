# Applying the scalar induction with component-tempered input

The theorem `Langlands.Endoscopy.CoTempered.starComponentApplication` proves
[`StarComponentApplicationStatement`](StarComponentApplication.md) at all of
its universe parameters. The statement is the ordered, component-tempered
form of the packet induction of AGIKMS, *Local intertwining relations and
co-tempered A-packets of classical groups*, arXiv:2410.13504v3,
Corollary 6.5.2 and §7; the proof below is a formal assembly of the assumed
implications and follows the Lean proof, not the text of the paper.

Throughout, `R = StarBounded.cut G.degree L` is the restriction of the local
system to degree at most `G.degree`, and `F`, `U'`, `C` are the restricted
common field, Aubert family and coordinates of the statement. The work is
done on `R`; the two conclusions are moved back to `L` at the end.

## Ordered data and the restricted hypotheses

Apply the second part of the assumed `OrderedNormalizationStatement`, with
the orbital identity `OrderedOrbitalStatement`, the matching identity
`Transfer.MatchingStatement` and the trivial endpoint, to each
`OrderedNormalization.Data` in the chart data `OrderedSwap.ChartData`: at
every presentation of a key in range, and at the matched single-block
presentation when there is one block. Keeping the duality, the ordered rows,
the fibers and the terminal comparisons of the chart data, this gives
`OrderedSwap.Data` on `R`.

The field `restrict` of `StarComponentLemmas`, an instance of
`StarComponentInputsStatement` at the cap `G.degree`, carries the packet
input and the component tempered input from `L` to `R`. The pairing
bijections at tempered parameters of indices of degree at most `G.degree`
give `StarTablePairings R G` after passing to the subtypes of the cut. The
field `family`, an instance of `StarBoundedFamilyStatement`, shows that
`U'` is assigned and satisfies the star and virtual relations because `U`
does.

The field `transfer`, an instance of `ComponentOrderedSwapStatement`, then
gives three facts on `R`: the second endoscopic character relation `ECR2`
at `G.key ψ` for every co-tempered `ψ`; the swap analysis `SwapAnalysis`;
and, for every presentation of a key in range, a co-tempered residual
parameter satisfying the product character relations
`Generic.ProductECR`.

## Geometry and the component inputs

The field `assembly`, an instance of `ComponentSwapAssemblyStatement`,
needs `ComponentSwapAssemblyLemmas` (the field `geometry`) and the two
statements `EqualExponentStatement` and `CoTemperedRowsStatement`. These
two are the first two parts of the theorem `UntwistedGL.identity` (module
`Langlands.Endoscopy.UntwistedGL.IdentityProof`). Assembly gives:

* the chart factors `Factors Y`;
* `Normalized` and `ResidualScalars` for every presentation of a key in
  range;
* a `SwapGeometry` for every such presentation, together with its
  `SwapGeometry.Reflection` when there is one block.

The field `row`, an instance of `ComponentSwapGeometryStatement`, applies
at each key in range. It gives multiplicity freeness of the packet, and it
gives compatibility of the operators from the swap geometry of every
presentation. These facts, with the restricted inputs, the `ECR2` relations
and the residual relations above, make up the structure
`StarComponentInputs R G U'`.

## Packet steps

The third part of the assumed `StarComponentPowerStatement` is applied on
`L`. Its inputs are the joint, power and initial lemmas of the statement,
the component tempered input and pairing bijections of `L`, the spectral
comparison, the common field `A`, the family `U`, the row models and the
label equivalence. It gives `StarPacketSteps` on `R` for the scope
`starScope R G (F.domain (R.ops G.extension))`, once power models
`StarPowerModels` for `R`, `F` and `U'` are given.

The power models are built from the segment models that the hypothesis
`StarSegmentModels` gives on `StarComponentInputs R G U'`. Their tower,
finiteness, nonvanishing, rank, sign, regularity, action, lower and diagram
data and their branch are kept as given. The remaining condition on the
table is obtained by applying `StarOddRestrictionStatement` to the one-pair
condition of the segment models, with `TableSeparationStatement` passed to
it. The separation hypothesis is the injectivity of the pairing at every
tempered occurrence of the restricted table. An occurrence of the cut table
has degree at most `G.degree`, so `StarTablePairings R G` gives this
injectivity.

## Tests and the distinguished action

Let `p` be a presentation with one block (`p.t = 1`) of a key `x` in range.
The private lemma `StarComponentApplication.residual_lt` shows that the
residual of `p` has strictly smaller degree than `x`. Indeed, `p.balance`
writes the degree of `x` as the degree of the residual plus twice the sum
of the block dimensions. Each block dimension `B.C.dim b` is positive as a
product of the positive factors `B.C.lPos` and `B.C.arthurPos`, and the sum
has one term. So `ComponentSwapGeometryStatement` applies to the residual,
which is co-tempered by the swap geometry of `p`, and its packet is
multiplicity free.

For each realized counting `N` of `p`, the field `tests`, an instance of
`StarFieldTestsStatement`, combines:

* the field test lemmas;
* the packet steps above;
* the single marked diagram `StarOneDiagram`, from the last hypothesis of
  the statement applied to `StarComponentInputs R G U'`;
* the normalization of `p`;
* multiplicity freeness of the residual packet.

It gives `HasStarTests` for `p` and `N`. Using multiplicity freeness at `x`,
it also gives `Distinguished` on every splitting.

## The two conclusions

*Distinguished action.* For a key in range, the tests give
`StarDistinguishedAt` on `R`. The second part of the field `action`, an
instance of `StarBoundedDistinguishedStatement`, transports it to `L`.

*Scalar action.* Let `ψ` be co-tempered. The second part of the field
`bound`, an instance of `StarBoundedStatement`, makes `Scalar` at `G.key ψ`
for `L` equivalent to `Scalar` for `R`. On `R`, apply the field
`reduction`, an instance of `ComponentScalarReductionStatement`. It is
applied with the restricted inputs, the assigned family `U'` and
compatibility at the ambient key `G.key ψ`, which lies in range. Its tower
hypothesis is the theorem `packetCharts` (module
`Langlands.Endoscopy.CoTempered.PacketChartsProof`), applied to the maximal
tests `DiagramStages (R.ops G.extension) G U'`, the coordinates `C`, the charts `Y` and
the chart factors. At each key in range, `packetCharts` asks for:

* compatibility;
* multiplicity freeness;
* normalization and residual scalars for every presentation;
* the diagram stages for a one-block presentation, on every realized
  counting and splitting.

The diagram stages are the third part of `ComponentSwapGeometryStatement`,
applied to the swap geometry of the presentation, its reflection and the
tests `HasStarTests` above.
