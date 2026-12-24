# Products of linear forms supported on local germs

In Arthur, *A stable trace formula I*, §1, pp. 16–19, the basis
convention involves products of local distributions and permits radial
derivatives at archimedean places. The products of §3 of *A stable trace
formula III*, pp. 39–41, consequently involve more than ordinary orbital
integrals. `GermTensor` treats the algebraic problem of evaluating a
product distribution on a germ of a sum of products.

For each index $i$ in a finite set, let $r_i:H_i\to\mathbb C^{X_i}$
and $d_i:H_i\to\mathbb C$ be linear maps. Given filters $L_i$ on $X_i$,
`Local` requires that $d_i(f)=0$ whenever $r_i(f)$ vanishes eventually
along $L_i$. Then `exists_on_germs` constructs a linear form on the space
of germs along the product filter, with values
$$
 D\left(\left[x\mapsto\prod_i r_i(f_i)(x_i)\right]\right)
 =\prod_i d_i(f_i).
$$
`tensor` selects one such extension. `agree` proves independence of the
extension on the span of the displayed germs.

First restrict to any rectangle $\prod_i S_i$ with $S_i\in L_i$.
Vanishing on $S_i$ implies vanishing of the local form. Hence each local
form factors through restriction to $S_i$ by a quotient followed by
linear extension from the range. Applying `productTransform` to these
linear extensions gives `on_rectangle`. Now take an element of the
tensor product whose function has zero germ. It is zero on some such
rectangle. The tensor product of the local forms agrees there with the
functional of `on_rectangle` after restriction, since the two linear
maps agree on all pure tensors. Consequently that element has zero
product value. Factoring through the germ map and extending from its
range finishes the existence proof. Span induction gives uniqueness on
the specified span.

`geometric` specializes to local orbital test quotients and elements of
`geometricAt`. In this case the vanishing implication is exactly membership
in the dual annihilator. No finite dimension assumption is needed. This
algebraic construction does not assert continuity of an extension to all
germs or identify it with a particular global basis vector.
