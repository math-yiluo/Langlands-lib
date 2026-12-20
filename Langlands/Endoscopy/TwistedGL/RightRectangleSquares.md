# The two squares of the right rectangle

This module proves the commutativity behind the two squares of the right rectangle in
Theorem 3.4.2 of Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining
relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, pp. 72–73.
For the upper square it proves the full statement. For the lower square it proves the
compatibility of induction in stages with the block equivalences. The predicates and maps
are those of [`RightRectangleStatement`](RightRectangleStatement.md).

## Casts and bijectivity

`inducedCast_inducedBlockMap` moves a cast of induced representations along equal block
data (`inducedCast`) past induced block maps that agree blockwise up to the cast.
`inducedBlockMap_bijective` says that induced block equivalences are bijective, through
`inducedBlockEquiv` ([`RightRectangleTransport`](RightRectangleTransport.md)).

## The upper square

Let \(\pi',\pi\) be block data on a shape \(D\) with equivalences \(e\), a parameter \(s\)
and a permutation \(r\). A reordering value
([`ReorderingValue`](ReorderingValue.md)) is `reorderingMap` applied to a normalized value
\(R\) for \(r\) on the data permuted by \(r^{-1}\). `reorderingMap` casts \(R\) along the
identification of the twice permuted data with the original data
(`reorderingMap_apply`).

* `reorderedEquivalences_heq` shows that after this identification the reordered
  equivalences are the original \(e_j\).
* `reorderingMap_naturality` applies `normalizedValue_naturality` to the reordered
  equivalences and then moves the cast past the induced map with
  `inducedCast_inducedBlockMap`.
* `isReorderingValue_existsUnique`: suppose the unprimed data have a reordering value
  \(A\), built from \(R\). Then `isNormalizedValue_conj` conjugates \(R\) to a normalized
  value for the primed data, and that gives a reordering value \(A'\). It is unique because
  normalized values are unique (`IsNormalizedValue.unique`).
* `reordering_square` is the upper square
  \(A\circ\Phi_2=\Phi_1\circ A'\) for any two reordering values. Here \(\Phi_2\) and
  \(\Phi_1\) are `induceBlocks` of the reordered and of the original equivalences.

## Induction in stages

Now let \(B\) be an outer block shape with refinement \(S\) and row data
\(\delta'_g,\delta_g\) on \(S_g\), with equivalences \(e_g\) and real exponents \(v_g\).
`refinementSourceEquiv`
([`RefinementInducedEquiv`](../../Representation/NormalizedIntertwining/RefinementInducedEquiv.md))
identifies the induction over \(B\) of the row products `refinedBlocks` with the induction
over the flattened shape. Evaluation at the identity of the inner Levi subgroup is the
identification on p. 73 of the paper.

* `flattenCoefficientTensor_map`: regrouping the nested tensor product into the flattened
  one is natural in the factors. Both sides are compared on pure tensors after the
  regrouping equivalence `sigmaRegroupLinearEquiv`.
* `blockRefinementEval_productEquiv`: evaluating a vector of a row product at the identity
  intertwines `productEquiv` ([`RightRectangleRows`](RightRectangleRows.md)) with the
  tensor product of the \(e_{g,j}\). This follows from `yEquiv_eval` and
  `inducedEval_inducedBlockMap`.
* `refinementCoefficientEval_naturality` combines the two previous lemmas on the
  coefficients.
* `refinementSourceEquiv_naturality`: on the flattened induction, the identification
  carries the induced map of the `productEquiv` of the rows to the induced map of the
  flattened equivalences \(e_{g,j}\). Here \(t\) is any outer shift and the flattened
  parameter is \(t_g+v_{g,j}\). The proof compares values at every group element
  (`induced_ext`) by `refinementSourceEquiv_eval` and the previous lemma.
