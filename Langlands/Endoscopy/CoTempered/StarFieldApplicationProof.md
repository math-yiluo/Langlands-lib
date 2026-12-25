# From the common-field comparison to scalar action

`starFieldApplication` proves `StarFieldApplicationStatement`: under the
collected implications `StarFieldApplicationLemmas` and the comparisons
`StarFieldComparisons` on the fixed common field, every splitting of a
realized one-factor presentation in range carries the distinguished
action, and the scalar relation holds at every co-tempered parameter of
the given group. This is the passage of AGIKMS, *Local intertwining
relations and co-tempered A-packets of classical groups*
(arXiv:2410.13504v3), Corollary 6.5.2 and §7, from the scalar equation
(⋆) on a selected summand to the scalar relation. The proof only combines
the listed implications; the hypotheses and universe parameters are those
of the statement.

Besides the implications in `StarFieldApplicationLemmas`, the proof uses
two theorems of the Library: `UntwistedGL.identity` (module
`Langlands.Endoscopy.UntwistedGL.IdentityProof`), whose first two
components are `EqualExponentStatement` and `CoTemperedRowsStatement`, and
`aubertRestriction` (module
`Langlands.Endoscopy.CoTempered.AubertRestrictionProof`), which proves
`AubertRestrictionStatement`.

## Auxiliary lemmas

The namespace `StarFieldComparisons` holds three private lemmas.

- `single`: the sum of a list `List.ofFn f` of length one is its entry at
  the unique index.
- `residual_lt`: for a presentation `p` of a key `x` with one GL factor
  (`p.t = 1`), the residual key has strictly smaller degree than `x`. By
  `p.balance` the degree of `x` is the residual degree plus twice the sum
  of the dimensions of the GL blocks. By `single` this sum is the
  dimension of the only GL block, a product of two lengths that are
  positive by `B.C.lPos` and `B.C.arthurPos`.
- `compatibleAt`: for a key `x` in range, dual induction for its Aubert
  row gives `Compatible` at `x`. If `x` lies at the given group, this is
  the second part of `aubertRestriction`, applied to the assigned row,
  the packet input and dual induction. If `x` has smaller degree, it is
  part of the relations supplied by the packet input at the given group.

## Common inputs

The swapped assembly `SwapAssemblyStatement`, applied to its lemmas
`SwapAssemblyLemmas`, to the first two components of
`UntwistedGL.identity` and to the hypotheses (including the field models
`A.M` and the swap and chart analyses), gives three facts: factorization
`Factors` on the charts, normalization and residual scalars at every
presentation in range, and for each presentation in range a swap geometry
`SwapGeometry` with its reflection comparison when the presentation has
one GL factor.

The swap geometry statement `SwapGeometryStatement`, at the given
assigned Aubert family, gives at each key in range three facts:
multiplicity-freeness of its packet, dual induction once swap geometries
exist for all its presentations, and the one-factor diagram stage
`DiagramStages` from a reflection comparison and star tests.

## Star tests at a one-factor presentation

Let `p` be a presentation with one GL factor of a key `x` in range, with
realized counting data `N`. The proof establishes `HasStarTests` for
`p` and `N`.

- The packet input holds at the group of `x`: at the given group it is a
  hypothesis, and at a group of smaller degree the packet input of the
  given group supplies the relations at that group and at every group of
  smaller degree.
- By `residual_lt` the residual key has smaller degree than `x`, so it
  lies in the lower range. Its co-temperedness is the field `co` of the
  swap geometry of `p`, so the swap geometry statement gives
  multiplicity-freeness of the residual packet.
- The field `standard` of the comparisons gives standard rows and the
  deletion comparisons for `N`.

For each inducing occurrence `d`, the equation `StarFieldEquationStatement`,
applied to its lemmas, the hypotheses, the labels and the Jacquet rows of
the comparisons, gives a selection `T` in the field domain with existence
inputs and the scalar equation at its mark. The field `mixed` of the
comparisons gives `StarMixedAt` for this selection and its paired map.
Rewriting the block index of the selection with `T.index` identifies the
paired map with the normalized block operator, as `T.operator` states. The
mixed statement `StarMixedStatement`, applied to the normalized product
statement, the packet input at the group of `x`, this identification,
normalization at `p` and multiplicity-freeness of the residual packet,
gives a column whose maps satisfy `StarTest` once the equation holds. The
selection's summand, data, key, the column's maps, the diagram
identification `T.diagram` and the test give the required witness for `d`.

## The first conclusion

For a splitting of a realized one-factor presentation in range, the
summand statement `StarSummandStatement`, from the field lemmas, applies
with multiplicity-freeness of the packet at `x` from the swap geometry
statement. Its second implication turns the star tests into the
distinguished action on the splitting.

## The second conclusion

Fix a co-tempered parameter `ψ` of the given group; its key lies in range.
At every key in range, dual induction holds: the swap geometries of the
assembly exist for all presentations, and the swap geometry statement
converts them into dual induction. The scalar reduction
`ScalarReductionStatement` applies at the key of `ψ` with dual induction
there, and leaves towers for all realized splittings of its presentations,
with the one-block tests `DiagramStages`.

These towers come from the chart statement `PacketChartsStatement`,
applied to the stages `DiagramStages`, the coordinates, the charts and the
factorization from the assembly. Its premise at each key in range consists
of compatibility (from `compatibleAt` and dual induction),
multiplicity-freeness (from the swap geometry statement), normalization
and residual scalars at every presentation (from the assembly), and the
diagram stage at every realized splitting of a one-factor presentation.
The last is the third part of the swap geometry statement, applied to the
swap geometry of the presentation, its reflection comparison and the star
tests above.
