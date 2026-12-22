# Removing an induced parameter

For the contributing symmetric roots, let $R(x)$ denote the product
of the dual root cocharacters on the positive coordinates of $x$, and
let $N(x)$ denote its norm on opposite pairs. `dualCoordinates` combines
the product on the norm kernel with `pullDual` on degree one. Its
regularity condition requires the original regularity on the first
component and continuity on the second.

The map `fromMiddle` of `TorusPushout` now sends $x$ to $(R(x),N(x))$,
since the retraction to the norm kernel preserves the positive
coordinates. The left action term on the extra coordinates is a product
over the reversed embeddings by `DualRoot.product_defect`.

For a parameter cycle $z$, write $D_w$ for the quotient section defect
applied to the signed evaluation of $z_2$. If the multiplicities on
the contributing orbits are odd, `remove_eq` computes the result of
removing the induced parameter $f$ of Mœglin–Waldspurger I.2.2 as

$$
 \left(w\mapsto (z_1(w)/R(f(w)), D_w),\ (z_2,1)\right).
$$

The second component of the cochain is $N(f(w))^{-1}=D_w$ by
`parameter_defect`. When regularity of the original parameter cochains
is continuity and the degree zero group is topological,
`regular_fromMiddle` and `regular_remove` prove regularity by continuity
of the finite product, norm and division in each component.
