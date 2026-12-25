# Preservation of the common choices

`starPresentationField` proves
[StarPresentationFieldStatement](StarPresentationField.md), the
intermediate implication for AGIKMS, *Local intertwining relations and
co-tempered A-packets of classical groups* (arXiv:2410.13504v3),
§§6.4–6.5 and §7.1. It keeps the hypotheses and universe parameters of the
statement.

## Weil coordinates on the fixed domain

The first conclusion comes from the [field statement](StarField.md),
applied to complete reducibility, the tensor parity result and the field
models `A.M` of the common field. For a marked occurrence in `starScope`, the
first clause of `StarCommonField.Fixes` identifies the place of its factors
with `A.P`. The [induction range](PacketCharts.md) `InRange` gives
co-temperedness of the ambient parameter. The presentation balance writes
the ambient degree as the residual degree plus an even number, and the
presentation keeps the family. This is a `RankChange` from the ambient
index to the residual index. The sign clause of
[`StandardRange`](GoodPartKeys.md) then gives the comparison of good
types required by `StarFieldStatement`. The local system presents both
parameters.

## Sources at the inducing occurrences

The private lemma `StarCommonField.sources` treats one inducing
occurrence. `Rows` supplies a standard row with the inputs to Lemma 6.4.2
at Arthur length `B.C.arthurDim (p.gl j)`. The
[source construction](StarSourceField.md) applied to the components of
`A` and to this row gives the [inducing and source data](StarSelect.md).
The constructed index is `j`, so the field `adim` of the inducing data
identifies `I.F.b` with that Arthur length. With `Q.ρ = X.ρ` and
`I.F.a = 1`, the inputs to Lemma 6.4.2 hold for the source.

Every [selection](StarReduction.md) `U` has `U.X.factors = I.F` and
`U.mark.ρ = Q.ρ`, so these inputs also hold for the mark. The private
lemma `StarCommonField.transfer` moves `Fixes` along an equality of
factors and a heterogeneous equality of base identifications. It
transports the place, Deligne length, character and measure equations
returned by the source construction to the mark. The selection identifies
the mark's Weil and segment representatives with those of the source,
which are those of `A.E`. So the mark lies in `A.domain`.

## Deletion of bad blocks

When the inducing parameter has bad blocks, `StarFieldDeletions` applied to
the mark gives the removed parameters and both induction comparisons. The
remaining field of [`StarDeletion`](StarApplication.md) is domain
membership for every `GoodPartImage`, and the theorem
`StarCommonField.good_part` proves it.

In a [`GoodPartImage`](GoodPartReduction.md) `Z`, the new factors equal
`Z.coord.factors Z.φ`. By its [definition](GoodPartStar.md) this
structure update of the original factors replaces only the residual degree
and the two residual parameters. Hence `Fixes` for the original factors
and base is, by definition, `Fixes` for the new factors with the original
base. `transfer` along `Z.factors` and `Z.base` gives the place and
Fourier conditions for the smaller mark. Composing the identifications
`Z.weil` and `Z.segment` with those of the original mark gives equality of
its Weil and segment representatives with those of `A.E`.
