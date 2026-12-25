# Extending the inducing comparison to the marked label

The theorem `starAmbientWeights` proves `StarAmbientWeightsStatement`
with the same universe parameters. This statement concerns the
comparison of the inducing and ambient packets in AGIKMS, *Local
intertwining relations and co-tempered A-packets of classical groups*,
Lemma 7.1.3 and §§7.2–7.5. The Lean proof does not follow a specific
argument of the paper. It combines the inducing comparison
`StarAubertWeightsStatement` with trace computations on the ambient
row.

## Normalized traces

The private lemma `tensorOne` computes the trace of a matrix with
entries `R i j * arthurEntry n 1 p q` in the product indexing
`Fin m × Fin n`. The trace is `trace R * n`. In other words, the
identity of the Arthur `SL₂` contributes the dimension `n` of its
representation.

Fix the packet case `c`. The function `starBaseTrace` divides the trace
on the Weil group (`d = 1`, `a = 1`) by the Arthur dimension of the
block.

* `keptTrace`: at the image `c.pres.keep j` of an inducing index `j`,
  the normalized ambient trace at `w` equals the character of the Weil
  representation of the inducing block `c.blocks.block j` at
  `c.T.field.move w`. The block trace catalog `BlockTraceCatalog B`
  exchanges the Weil coordinates of the ambient key for those of the
  inducing key: both are matched with the same element through
  `c.T.field` and `c.T.field₀`. The field `trivialDeligne` removes the
  diagonal correction `ν.diagonal z` in `wdWeil`. The field
  `identifies` and `tensorOne` then give the Arthur dimension as a
  factor, which cancels.
* `addedTrace`: at an ambient index `k` whose block is the GL block
  `c.pres.gl c.T.j`, the normalized trace is the trace of the marked
  Weil representation `c.X.D.factors.ρ` at `c.T.field.move w`. The
  fields `adim` and `gl` of `c.T` identify the Arthur dimension and the
  traces. Then `tensorOne` is applied twice, first to the Arthur factor
  `b` and then to the Deligne factor `a`. The case hypothesis
  `c.X.gl : a = 1` makes the second factor trivial.
* `addedIff`: for every inducing index `j`, the label of `j` equals the
  marked label `c.X.block` exactly when the normalized ambient traces at
  `c.pres.keep j` and at `k` are equal. Through the field `gl` of
  `c.blocks` (the constituents of `ρ`), the basis embedding
  `c.blocks.basis` and the field `weil`, the equality of labels becomes
  an equality of irreducible bases. Equivalent representations have the
  same trace function (`traceFunction_eq_of_equiv`), which gives one
  direction. In the other direction, the equality of characters on the
  Weil group recovers the irreducible constituent
  (`weilConstituents_of_trace` with `weilConstituents_irreducible`).

## Choosing the embedding

The hypothesis `StarAubertWeightsStatement`, applied to `c.blocks`, the
inducing bases `D`, the trace criterion for `D` and the given
embedding, produces `b : W ↪ I.Class` with `b (c.blocks.label j) =
D.base j` for every inducing index `j`.

Suppose some ambient index `k` has block `c.pres.gl c.T.j`. Let `σ` be
the transposition of `b c.X.block` and `A.base k`, and set `e = b`
followed by `σ`. For each inducing index `j`, `addedIff`, the trace
criterion for `A`, agreement of the bases on kept blocks and the
property of `b` give

`b (c.blocks.label j) = b c.X.block ↔ b (c.blocks.label j) = A.base k`.

So `b (c.blocks.label j)` equals both transposed classes or neither of
them. In both cases `e (c.blocks.label j) = D.base j`. Moreover,
`e c.X.block = A.base k`. By `addedTrace`, every ambient index `l` with
the GL block has the same normalized trace as `k`. The trace criterion
for `A` then gives `A.base l = A.base k`. If no ambient index has the
GL block, take `e = b`.

## Ambient labels

Finally, the bijection `c.pres.places` decomposes each ambient index
into a kept inducing index or an inserted copy. `ambientName` gives the
label of the inducing index in the first case and `c.X.block` in the
second. For a kept index `c.pres.keep i`, the identity follows from the
property of `e` on inducing labels and agreement on kept blocks. Since
`c.T.one` says the presentation has a single GL index, an inserted
copy has block `c.pres.gl c.T.j` by `c.pres.inserts`, and the previous
paragraph applies.
