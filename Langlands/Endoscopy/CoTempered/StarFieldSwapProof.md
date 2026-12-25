# Constructing the common-field Jacquet comparisons

`starFieldSwap` proves `StarFieldSwapStatement` from the module
`Langlands.Endoscopy.CoTempered.StarFieldSwap`, with the universe
parameters and hypotheses of that statement. The statement concerns the
two rows of a one-factor presentation in AGIKMS, *Local intertwining
relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3, §§7.1–7.5; the proof assembles the implications
collected in `StarSwapLemmas` and adds no new representation theory.

## Labels before the Jacquet table

The proof takes one permutation `σ` of the blocks from the field exchange
implication `FieldExchangeStatement`, applied to the field models of the
common field, the packet coordinates and the closure of the field catalog
under swapping. It transports the field models to the place of the given
case along the place equality of the common-field domain, and inverts the
Weil labeling of the case, which is bijective because it is injective and
assumed surjective. The labeling `M` of the conclusion is the tempered
labeling `StarFieldModels.temperedLabels` built from these models, `σ` and
the inverse labeling, with the block label of the case as the value at
blocks whose Weil part is reducible.

The field labeling implication `StarFieldLabelsStatement`, applied with the
same `σ`, gives the trace catalog, the linear independence of the catalog
traces, the tempered block labels at every tempered key and the ordinary
segment labels `Z` with their two properties. All of these are produced
before a Jacquet table is introduced, and none depends on one: the
conclusion `∃ M Z, … ∧ ∀ T : JacquetTable B W, T.L = M → …` is proved by
fixing `M` and `Z` first and only then quantifying over tables `T` with
`T.L = M`.

## The comparisons for a table on these labels

Fix a Jacquet table `T` with `T.L = M`.

- The residual key of the presentation has degree at most that of the
  case, by `residualBound`, and so lies in the degree range of the Aubert
  family.
- The residual key is co-tempered. A private lemma shows that block
  models detect triviality on the Deligne `SL₂` factor: the comparison of a
  block with its model is a conjugation, so one is the identity exactly
  when the other is. Through the block criterion
  `PacketTable.coTempered_iff_blocks` at both presented keys, every block
  of the residual key is a block of the case key by the block decomposition
  of the presentation, and co-temperedness of the case key passes to the
  residual key.
- The proof chooses the two rows of the assigned Aubert family at the case
  key and at the residual key. The original key of each row is tempered,
  so rewriting `T.L` to `M` makes the tempered block labels available at
  both original keys, with the field coordinates of the case and of the
  residual key respectively.

## The pairing bijections

The two tempered parameters are those of the original keys of the two
rows: the original key of a row at a key `x` has the index of `x` and the
tempered parameter of the row's Aubert swap. The hypothesis that the
pairing at every tempered parameter of an index of degree at most that of
`G` is bijective covers both, but the proof uses it only at the original
key of the row at the case key, because the joint comparison implication
asks for injectivity of the pairing there alone, and only at good parity.
A private lemma decomposes that key into its index and parameter,
identifies its field with the extension of the index, and takes the
injective half of the bijection. The degree bound is the bound of the case
key in the degree range, since the original key has the same index, and
temperedness comes from the row. The labeling implications use no pairing
hypothesis.

## Assembly

The joint comparison implication `StarChosenSwapStatement` is applied to
the weight, ambient-weight, label-exchange, swap and trace-row
implications of `StarSwapLemmas`, to the case and the table, to the common
bases of the two rows, which read the normalized block traces and agree on
the blocks kept by the residual inclusion, to assignment of both rows, the
trace catalog and its independence, the exchange property of `σ`, the
component maps of both rows for the same `σ`, the tempered labels at the
two original keys, the embedding of labels into infinitesimal classes, and
the injectivity above. It returns the Jacquet comparison on the residual
row, with its inducing group and its identified dual model, and at good
parity a companion on the row at the case key. Together with the
co-temperedness of the residual key this is the conclusion.
