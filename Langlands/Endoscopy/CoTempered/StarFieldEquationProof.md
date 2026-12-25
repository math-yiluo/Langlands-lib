# Applying the induction with fixed field choices

`starFieldEquation` proves `StarFieldEquationStatement`: under the
collected results `StarFieldEquationLemmas`, every inducing occurrence of a
one-factor presentation in range has a selected actual summand that
satisfies the scalar equation (⋆) of AGIKMS, *Local intertwining relations
and co-tempered A-packets of classical groups* (arXiv:2410.13504v3), §7,
and keeps the common place, Fourier and segment data of the field.

## Auxiliary lemmas

The module proves five private lemmas.

- `single`: the sum of a list `List.ofFn f` of length one is its only entry.
- `good_lt`: for a good part `q` of a one-factor presentation `p` whose
  residual parameter has a bad block, the ambient key of `q` has strictly
  smaller degree than that of `p`. Deleting the bad blocks removes a block
  `c` of positive dimension `B.C.dim c`, a product of two positive
  lengths, so the residual degree drops. The balance equations
  `p.balance` and `q.balance` add the degree of the same paired block
  (`GoodPart.block`) to both residual degrees, so the strict inequality
  passes to the ambient keys.
- `ground_compatible`: the field models `StarFieldModels` are ground
  compatible. Each Weil coordinate agrees with the fixed identification
  `P.base` of the ground Weil group, which is injective.
- `deligne_trivial_iff`: block models conjugate the block at any key to one
  fixed representation, so triviality of the Deligne `SL₂` action on a
  block does not depend on the key.
- `residual_coTempered`: co-temperedness passes from a presented key to the
  residual key of a presentation when that key is presented. By
  `PacketTable.coTempered_iff_blocks`, co-temperedness at a presented key
  means that the Deligne action is trivial on every block. The blocks of
  the residual key are among those of the ambient key
  (`Presentation.blocks`), and `deligne_trivial_iff` moves triviality
  between the two keys.

## The main proof

The presentation result `StarPresentationFieldStatement` gives the Weil
coordinates on the induction domain. At the given presentation and
occurrence it also gives the inducing parameters, the source with its
inputs of Lemma 6.4.2, and three properties of every selection: it lies in
the field domain, it has the inputs of Lemma 6.4.2, and it has a deletion
datum when the bad part is nonempty. By `ground_compatible` the catalog
result `StarCatalogStatement` applies to the field models. It gives the
trace catalog `BlockTraceCatalog` and the linear independence of block
traces at every key. The Jacquet branch result `StarBranchesStatement`
then constructs the induction steps from this linear independence, from
`residual_coTempered` at every key in range and from the given rows.

Two comparisons are then prepared for the scalar reduction.

- For a good residual parameter, a marked occurrence in the scope has pure
  Weil coordinates. The Weil coordinates give an equivalence of labels,
  and the proof composes it with the given equivalence between the label
  type `W` and the irreducible basis at the common place.
- For a nonempty bad part, the deletion datum of the selection gives the
  removal data, with semisimplicity from complete reducibility. By
  `good_lt` each good part has an ambient key of smaller degree, so it lies
  in the induction range. Its mark keeps the common data, and the same Weil
  coordinate argument applies to it.

The scalar reduction `StarReductionStatement`, applied to these two
comparisons at the given inducing occurrence, returns a selection and its
equation. The conclusion consists of this selection and its equation,
together with its membership in the field domain and its inputs of
Lemma 6.4.2.
