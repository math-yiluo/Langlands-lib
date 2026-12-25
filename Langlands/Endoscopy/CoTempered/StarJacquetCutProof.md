# Recovering the occurrence map and endpoint

`starJacquetCut` proves `StarJacquetCutStatement` with the same universe
parameters. Write $x$ for the key of the occurrence $\sigma$, $y$ for the
key realizing the lowered labels and $w(z)$ for the dimension of the Weil
basis class `basis z`.

## Labels, block sizes and degree

Fix a key with `TemperedBlockLabels`. Each block has an irreducible matrix
model whose only Weil constituent is the basis class of its label. An
irreducible model is its own constituent (`weilConstituents_irreducible`),
so $w$ of the label equals the rank of the model. Evaluating `trace_eq` at
the identity then gives the catalog dimension of the block as $w$ of the
label times its length. The key has no bad blocks, so summing over the
blocks and applying `PacketTable.degree` shows that `JacquetBlocks.dim w` of
the label multiset is the standard degree of the key.

Two blocks of the key may be equal in the catalog. Then their product traces
agree at every Weil element and every element of the Deligne $\mathrm{SL}_2$,
with the Arthur $\mathrm{SL}_2$ at the identity. From this,
`InitialOrdinary.matchLabel` reads off equal Weil classes and equal lengths.
Conversely, `TemperedBlockLabels.faithful` recovers equality of the blocks
from equal labels using `BlockTraceCatalog`. So for both $x$ and $y$ the
isomorphism relation of the good family is equality of labels.

## Lowering the multiset

Let $d\ge 2$. Multiset induction rewrites `lowerBlocks ρ d φ` in two steps.
First filter out the copies of $(\rho,d)$, but only when $d=2$. Then apply
`shortenLabel (ρ,d)`, which replaces $(\rho,d)$ by $(\rho,d-2)$ and fixes
every other label. A second induction gives
$$\dim_w \varphi = \dim_w(\mathrm{lowerBlocks}\,\rho\,d\,\varphi)
  + \operatorname{count}_{(\rho,d)}\varphi\cdot 2\,w(\rho).$$

By hypothesis the label multiset of $y$ is `lowerBlocks` of the label multiset
of $x$. Write the right side in the filtered and mapped form. On one side is
the label map of $y$ on its finite index type. On the other is `shortenLabel`
composed with the labels of $x$, restricted to the indices kept by the
filter. Both have the same image multiset, so `exists_equiv_of_map_univ_eq`
gives a label-compatible equivalence between the indices of $y$ and the kept
indices of $x$. Composing with the subtype inclusion gives an embedding `f`.
Each label of $y$ is the shortened label of its image under `f`. The indices
of $x$ outside the range of `f` are exactly those with label $(\rho,2)$ when
$d=2$. Every kept occurrence has its own index. Thus the matching holds even
when a shortened copy $(\rho,d-2)$ collides with a label already present in
$x$.

## The shortening

These facts give the fields of `JordanShortening` from the good family of $x$
to that of $y$, with distinguished label $(\rho,d)$:

- `length` comes from $2\le d$;
- the labels, their positivity and the dimensions $w$ come from $x$;
- `f` and its complement come from the matching above;
- the two isomorphism relations come from the block comparison, transported
  for $y$ along the label identity under `f`;
- the two block size formulas come from the trace evaluation, using a case
  split on `shortenLabel` for $y$.

The `TableShortening` has key $y$ with its temperedness and good parity.
Its field `source` holds by definition and `target` is the label identity.

## Degree drop

Apply the degree formula to $x$ and to $y$, then substitute the realization
hypothesis and the hypothesis that `D.rank ρ` equals $w(\rho)$. The
identity for $\dim_w$ above then gives
$\deg x = \deg y + n\cdot 2\,\mathrm{rank}\,\rho$. The count $n$ in the
statement is taken with the decidable equality supplied on $W$. It agrees
with the classical instance used by `lowerBlocks` because decidable equality
is a subsingleton.

## Endpoint

The proof inducts on the length of a chain `D.Reaches ρ H n M`. Each step uses
the fields `family` and `degree` of `TableJacquetData.Tower`. This shows that
the index of $M$ lies in the family of the index of $H$, and that the degree
drops by $n\cdot 2\,\mathrm{rank}\,\rho$.

Take $H$ to be the group of $x$. Its index is the classical group of $x$ by
`PacketTable.group_eq`. By the degree drop above, the index of $M$ has the
degree of the classical group of $y$. Both indices lie in the family of $x$,
using the same-family hypothesis for $y$. Family and standard degree determine
an `Index`, so the index of $M$ is the classical group of $y$. That is the
index of the group of $y$, and injectivity of `PacketTable.index` gives that
$M$ is the group of $y$. The field `unique` of `TableJacquetData.Tower` is not
used.
