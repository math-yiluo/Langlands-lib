# Matching the Jacquet operators to the assigned packet rows: the proof

`starMatchedRow` proves `StarMatchedRowStatement` from the module
`Langlands.Endoscopy.CoTempered.StarMatchedRow` ([the statement](StarMatchedRow.md)),
with the universe parameters and hypotheses of that statement. The
statement belongs to the induction for the scalar equation in
Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining relations and
co-tempered A-packets of classical groups*, arXiv:2410.13504v3,
§§7.2–7.5. The proof combines the implications collected in
`StarRowLemmas` with the Jacquet criterion and adds no new representation
theory. Throughout, `R` is the cut system `StarBounded.cut G.degree L`,
`F` is the restricted common field `StarBounded.field G.degree A`, and
`U'` is the restricted family `StarBounded.family U`. The matched row is
stated for `U'`.

## The bounded Jacquet construction

The construction `StarJacquetTableStatement` is applied at the field tag
`G.extension` to the spectral implication and the independence of local
characters in `StarRowLemmas`, to the Jacquet criterion, and to the
tempered input, the pairing bijections `StarTablePairings L G` and the
spectral comparison `StarSpectral.InRange (L.transfer G.extension) G.degree`
on the original system. It returns three things on the cut system:

- the pairing bijections `StarTablePairings R G`;
- the good-parity implication: if an occurrence at a tempered key has the
  irreducible class of some `TableOcc` (a tempered occurrence all of whose
  blocks have good parity), then that key has no bad blocks either;
- for every `StarTableData` on given labels, a `JacquetTable` with exactly
  those labels and operators and with the `Previous` property.

## Restricting the assigned family and its labels

`StarBoundedFamilyStatement` shows that `U'` is assigned, because `U` is
assigned by `StarRowModels.assigned`. The Weil labels of the row models
restrict along `StarBounded.labels` to Weil labels of the restricted bases
`StarBounded.bases` over the restricted field models. The base comparison
`StarBaseLabelsStatement`, applied to these labels, gives a `StarBases`
structure for `U'`. Applied with the surjectivity of the naming
(`StarRowModels.full`) and the given equivalence of `W` with the label
type `A.P.Label` of the common field, it also gives an embedding of `W`
into the infinitesimal classes of `U'`. The restricted coordinates are
`StarBounded.coordinates G.degree` of the given packet coordinates. The
closure of the field catalog under swaps and the agreement with the
component maps are the corresponding fields of `StarRowModels`. They are
accepted for `F` and `U'` as they stand, because the restriction keeps the
field models, the block catalog and the swaps of each row.

## Labels before the operators

The comparison `StarFieldSwapStatement` is applied to the swap
implications `StarSwapLemmas` and to the cut system `R` and the index `G`,
with the pairing bijections on `R` from the first step. Its other
arguments are `U'` with its assignment and bases, the restricted
coordinates, the field `F` with its closure and component hypotheses, the
embedding of `W`, and the given case `c` with its surjective basis. It
gives the table labels `M`, the initial segment labels `Z`, a block trace
catalog, the marked label and the ordinary segment labels. For every key
`x`, `(temp x).1` shows that coordinates exist. If `x.G.Tempered x.ψ`
holds, `(temp x).2` shows that `TemperedBlockLabels M c.blocks.basis x e`
is nonempty for every choice of coordinates `e` at `x`. Together these
data form the `StarRowLabels` of the conclusion. The same application
supplies the inducing and ambient comparisons for every Jacquet table `T`
with `T.L = M`. The labels are thus fixed
before any `StarTableData` is introduced, as the order of quantifiers in
the statement requires.

## The matched row for given operators

Let `Y` be `StarTableData` on the labels `M`. The bounded construction
gives a Jacquet table `T` with `T.L = M`, `T.jac = Y.jac` and `T.Previous`.
The assertion of `StarFieldSwapStatement` for this `T` gives the
co-temperedness of the residual key and a `JacquetSwap` `D` on the labels
`T.L`. It also gives `D.I = U'.R`, the identification of `D.row` with the
source row of `U'` at the residual key, and the equality `D.dual = U'.J`.
The group of the irreducible class `D.occ.code` is the inducing group
`c.X.D.inducing.group`. The model, in that group, of the image of this
class under the duality of `U'` is the inducing model `c.X.D.π₀`. In good
type there is a `JacquetAmbient` comparison whose row is the source row
of `U'` at the key of the case. These are the corresponding fields of
`StarMatchedRow`, used as they stand.

## The permutation and its action

The duality `U'.J` has the dualities of `U.J` on the groups. Each is
injective by the definition of a duality and surjective by
`StarRowModels.onto`, so each is a bijection of the irreducible classes of
its group. A private definition forms the permutation of `TableIrr`, the
disjoint union of these classes over the groups, that applies the
duality on each group, and takes its inverse as `perm`.
`JacquetHead.Action D.dual perm` asks that the inverse of `perm` send each
class `⟨H, π⟩` to `⟨H, D.dual H π⟩`. After rewriting `D.dual` to `U'.J`,
this holds by definition.
