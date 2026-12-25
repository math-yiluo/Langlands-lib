# Matching under the table labels alone

`starPowerRow` proves `StarPowerRowStatement`, the
[assigned swaps for a prescribed Jacquet table](StarPowerRow.md), with the
same universe parameters `u g r i o w t v k a l s`. The statement belongs to
the induction of Atobe, Gan, Ichino, Kaletha, Mínguez and Shin,
*Local intertwining relations and co-tempered A-packets of classical
groups*, [arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3),
§§7.2–7.6. The proof is a direct assembly of the implications collected in
`StarRowLemmas`; it uses the axioms `propext`, `Classical.choice` and
`Quot.sound` only.

Write `lem` for the given `StarRowLemmas`, `H` for the given
`StarRowModels U A`, `R` for `StarBounded.cut G.degree L`, `B` for the
packet table `R.table G.extension`, `F` for `StarBounded.field G.degree A`
and `U'` for `StarBounded.family U`.

## Inputs on the bounded system

- **Good parity.** `lem.spectral`, the statement `StarSpectralStatement`,
  applied to `L`, `G`, the tag `G.extension`, the tempered input and the
  spectral comparison in range, gives two conclusions about the table
  `B`. The proof uses the second: if the code of a table
  occurrence is the pair of the group and the label of an occurrence `j` at
  a tempered key `y`, then `(B.P y).bad = 0`. This is the field `nobad` of
  the row.
- **Pairing bijections.** The hypothesis `StarTablePairings L G` is
  restricted to `StarTablePairings R G`. For an index `J` with
  `J.degree ≤ G.degree` and a tempered parameter, the occurrences of the cut
  packet are the original occurrences carrying a proof of this degree bound,
  with the same pairing (`StarBounded.table`). Injectivity follows from the
  original injectivity on the underlying occurrences (`Subtype.ext`).
  Surjectivity takes an original preimage and attaches the degree bound,
  which holds for every occurrence at `J`.
- **The assignment.** The first equivalence of `lem.family`, the statement
  `StarBoundedFamilyStatement`, turns `H.assigned : U.Assigned` into
  `U'.Assigned`.
- **Bases and names.** `lem.bases`, the statement
  `StarBaseLabelsStatement`, applied to the restricted Weil labels
  `StarBounded.labels H.labels`, gives a `StarBases U'` and an embedding
  clause. The restricted labels have the same naming function as
  `H.labels`, so `H.full` supplies its surjectivity. Together with the
  given `Nonempty (W ≃ A.P.Label)` this yields `Nonempty (W ↪ U'.R.Class)`.

## Choice of the labels

`lem.swap`, the statement `StarFieldSwapStatement`, is applied with the
comparisons `lem.comparisons` to `R`, `G`, the restricted pairings, `U'`,
its assignment, the bases above, the restricted packet coordinates
`StarBounded.coordinates G.degree H.coordinates`, the bounded field `F`, the
two swap hypotheses `H.closed` and `H.component`, the embedding of `W`, the
case `c` and the surjectivity of `c.blocks.basis`. It returns table labels
`M`, initial segment labels `Z`, a block trace catalog, the coordinate and
tempered block label clauses, the marked block equality and the ordinary
constituent equality. These seven pieces are exactly the fields of the
`StarRowLabels` chosen in the proof; the coordinate and tempered clauses
are the two components of the conjunction returned by `lem.swap`.

The last conclusion of `lem.swap` concerns an arbitrary `JacquetTable` on
the labels `M`. The labels are therefore fixed before any table is given.

## Recovery of the row for a given table

Let `T` be a Jacquet table with `T.L = M` and `T.Previous`. The last
conclusion of `lem.swap` at `T` gives:

- co-temperedness of the residual key;
- a `JacquetSwap` `D` on the blocks of `c` and the labels `T.L`, with
  `D.I = U'.R`;
- the comparison of the inducing swap: `D.row` agrees (as `HEq`) with the
  assigned row `U'.source` at the residual key `c.pres.residual`;
- the duality equality `D.dual = U'.J`;
- the group and model comparisons for the inducing representation;
- the comparison of the ambient swap: when
  `B.C.goodType (B.P c.key).group (c.pres.gl c.T.j)` holds, a
  `JacquetAmbient` whose row agrees (as `HEq`) with the assigned row
  `U'.source` at the key `c.key`.

The permutation `perm` of `TableIrr B` is the inverse
of `Equiv.sigmaCongrRight` of the fiberwise maps `U'.J.dual J`. Each of
these is a bijection: injective by the duality and surjective by
`H.onto J`, since the duality of `U'` has the same maps as that of `U`.
`JacquetHead.Action D.dual perm` asks that `perm.symm ⟨J, π⟩` be
`⟨J, D.dual J π⟩`. After rewriting `D.dual` to `U'.J`, this holds by
definition of `perm`.

The `StarPowerRow` is then assembled from `T` itself, the label equality,
`T.Previous`, the good-parity clause, and the data and comparisons just
listed, including both swap comparisons and the action of `perm`. Its
table field is the given `T`, so the equality of this field with `T`
required by the statement holds by `rfl`.
