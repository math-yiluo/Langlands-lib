# Obtaining the Weil coordinates from a common tensor catalog

`starField` proves `StarFieldStatement` from the module
`Langlands.Endoscopy.CoTempered.StarField`, with the same hypotheses and
universe parameters. This statement is an auxiliary implication for the use
of a single Weil group in AGIKMS, *Local intertwining relations and
co-tempered A-packets of classical groups* (arXiv:2410.13504v3),
Corollary 6.5.2 and §§7.1–7.2. The Lean proof is an assembly. It
combines the tensor tests of `StarTensorStatement` with complete
reducibility and character rigidity, and the steps below follow the Lean
declarations of this module.

Fix a place `P` and common representatives `M : StarFieldModels P B`.

## Compatibility across indices

`StarFieldModels.compatible` proves `GroundCompatible M.models`. By
`M.agrees`, at every key `x` the common Weil map of the index `x.G` sends
`w` to the element of the extension's Weil subgroup whose value is
`P.base (ground x.G w)`. Two such elements are equal exactly when their
values are, and `P.base` is injective. So, for any two keys, elements of
the Weil groups of their indices have the same image in the ground group
if and only if they have the same common coordinate.

`StarFieldModels.at_key` rewrites `BlockModels.trace`: the trace of a
table block at a key on `((w,d),a)` is the trace of the common
representative on `((M.models.weil x.G x.field_eq w,d),a)`.

## Restriction to co-tempered keys

For a block at any key, `BlockModels.compare` provides one linear change of
basis that conjugates the action of `((w,d),a)` on the table block into the
action of the corresponding element on the common representative. At
`w = 1` and `a = 1` the common Weil map sends `1` to `1`. Hence the private
lemma `on_deligne` shows that the Deligne element `((1,d),1)` acts trivially
on the table block if and only if it acts trivially on the common
representative. The common representative is the same at all indices.

`StarFieldModels.residual_co` uses `PacketTable.coTempered_iff_blocks`. On
a presented key, co-temperedness is equivalent to trivial Deligne action
on every block. The field `Presentation.blocks` writes the blocks of `x` as
those of `p.residual` plus the GL blocks and their duals, so each block of
the inducing key is a block of `x`. If `x` is presented and co-tempered,
`on_deligne` moves triviality from the block at `x` to the common
representative and then to the same block at `p.residual`. Therefore the
presented inducing key is co-tempered.

`StarFieldModels.first_trivial` shows that the Deligne factor acts
trivially on the first factor `M.first b`. Here `b` is a block of a
presented co-tempered key. The Deligne element acts trivially on `M.rep b`.
By `TensorFormula.act_first`, the action of `(1,d)` on `M.first b` is read
off from column `0` of the tensor model. `column_injective` then gives
`(M.first b).val (1,d) = 1`.

## Irreducibility after restriction to the norm graph

`StarFieldModels.simple_weil` shows that the restriction
`wdWeil (artinNorm P.F P.E) (M.first b)` of the first factor to the graph of
the norm is irreducible. Let `f` be the projection from the product of the
Weil group and `SL₂` to the Weil group. By `first_trivial`,
`(M.first b).val (w,d) = (M.first b).val (w,1)`. Hence the composite of the
norm-graph restriction with `f` equals the whole first factor, which is
irreducible by `M.simple b`. Since `f` is surjective, `isIrreducible_restrict_iff`
passes irreducibility to the norm-graph restriction. The definition
`StarFieldModels.block` assembles `M.first b`, `M.rep b`, `M.tensor b` and
this irreducibility into a `WeilArthurBlock`.

## Comparison of parity by character equality

The private lemma `parity_of_trace` considers two representations `U`, `W`
of the Arthur group of the extension's Weil subgroup with equal traces
everywhere. Then they have the same parity for every conjugation datum and
sign. Their characters agree. `CompleteReducibilityStatement` makes both
semisimple. `equiv_of_character_eq`, Brauer–Nesbitt in characteristic zero,
gives an equivalence. `HasParity.pull` transports invariant forms along the
equivalence in both directions.

## Assembly

Assume the hypotheses of the second conjunct, and substitute
`P = D.factors.place T.base`.

* `residual_co` gives co-temperedness of `p.residual`.
* Each good occurrence `(B.P p.residual).block j` is a block of
  `p.residual`. So `StarFieldModels.block` at `p.residual` gives the Weil
  blocks.
* The common Weil maps at `x` and `p.residual` coincide with `T.field.move`
  and `T.field₀.move`. By `M.agrees` and the `agrees` fields of the two
  coordinates, both sides have the same value `P.base (ground _ w)`.
  `at_key` therefore gives the trace identities required in
  `StarTensorData`.
* Since `T.field.move` is surjective, `at_key` and `T.gl` show that the
  common representative of the marked GL block `p.gl T.j` has the same
  traces on the full Arthur group as `D.factors.gl`.
* The sign is `M.sign (B.P x).group`. Every good occurrence of the inducing
  parameter has the good type of `p.residual`'s group. By the hypothesis on
  type tests it also has the good type of the ambient group, and `M.good`
  converts this into parity of `M.rep` with that sign. For the marked block,
  `M.good` followed by `parity_of_trace` replaces `M.rep (p.gl T.j)` by
  `D.factors.gl`. The conjugation `D.factors.action` is the conjugation in
  `M.good` for this place.

These data form a `StarTensorData T`. Both keys are presented, both are
co-tempered and the inducing parameter has no bad part. So
`StarTensorStatement` yields `StarGoodBlocks T` together with the
comparison of the parities of the Arthur dimensions of good occurrences
with equal base classes. This is `StarWeilCoordinates T P.Label`: the
labels `P.Label` are by definition the irreducible classes of the fixed
Weil group, and the identity equivalence identifies them.
