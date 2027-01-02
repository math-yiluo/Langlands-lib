# Evaluating systems on smooth representations

Let `D` be a geometry for a topological group $G$ in `Type u` and $κ$ a
field in `Type uk`. Assume invertible pro-order over $κ$ for the strict
levels. For a system `E` at $b$ and a smooth representation on a space
in `Type (max u uk)`, `System.eval` applies the local central idempotent
to the restriction to each $K(x,b)$. `eval_central` is centrality on this
restriction. `eval_natural` covers arbitrary intertwining maps between
smooth representations. `eval_equiv` transports the projections by the
ambient action, using the conjugation identity for `translateBy`.

The key identity in `center_face` is a product in the category center.
When $x$ lies in the closure of the cell of $y$, multiply the idempotent
at $y$ by the image of the one at $x$ under the invariant-center map.
The result is the idempotent at $y$. Indeed `Sel.Invariant.compare_fixed`
identifies the image with the idempotent for the raised selection, and
`Sel.le_iff_center` applies to the face inequality. Evaluating the product
and using commutativity gives both absorption laws (`eval_face`). Mutual
incidence gives constancy on each cell. Subdivision via
`PureSystem.Propagation` retains the operators by definition.

For $s\le b$ and a grid refining the old cells, `center_float` identifies
the idempotent after floating with the image under comparison at the same
point. The restriction calculation of `System.act_float` gives `eval_float`.
For the trivial-class system the operators are normalized averages by
`Sel.act_trivialClass`.

`System.evalSupport` is the nonzero locus of the operators. By
`mem_evalSupport` it consists exactly of points where some selected
simple occurs in the restriction. A nonzero map from such a simple gives
a nonzero vector fixed by the projector. Conversely if all maps from
selected simples vanish, the projector vanishes by `Components.ext` and
its action on the other simples. Thus evaluated support is contained in
system support. It is invariant under translation, saturated by cells,
closed under passage to faces and unchanged by floating. Neither the
occurrence of every selected class nor finite rank of the operators is
required.
