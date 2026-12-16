# Relative scalars for complementary Levi subgroups

Let $D,E$ be groupings of the same small blocks, with a common distinguished small block. Write $d(k),e(k)$ for the respective parts containing $k$. `Grouping.Complementary` requires the two spaces of real functions constant on parts to span all real functions on the small blocks and to intersect in the constants. In coordinates modulo constants, this expresses the direct sum condition for the two intermediate centers.

`Complementary.rootEquiv` gives the change of scalar indices from P. Mezo, *Matching of Weighted Orbital Integrals for Metaplectic Correspondences*, §4, Lemma 3, p. 489. The ambient group is one general linear group. The small blocks play the role of $M_1$ and the two groupings that of $M$ and $L_1$. Given roots of unity on the $D$-parts normalized at the anchor, restrict them to the small blocks in each $E$-part and divide by their value at its pivot. This gives a bijection onto the product of relative scalar sets in the $E$-parts.

The proof of injectivity applies the intersection condition to the real indicator of a nonidentity ratio. Surjectivity uses `Complementary.factor`. For each small block $a$, solve
$$x_a(d(k))-y_a(e(k))=1_{k=a}.$$
For any labels $b_a$ in a commutative group, map the real number $x_a(d(a))$ to $b_a$ and every other real number to the identity. The images of $x_a(d(k))$ and $y_a(e(k))$ agree for $k\ne a$ and have ratio $b_a$ at $k=a$. Multiplying over $a$ writes the labels as quotients of two tuples constant on parts. Applied to the desired pivot-normalized labels, the first tuple gives the preimage after normalization at its anchor.

`component_outerTranslate` computes the residual diagonal translation in each $E$-part. For functions invariant under these diagonal translations and positive degree, `Complementary.outer_sum` uses the bijection and finite distributivity to turn the outer sum of products into a product of inner sums. This is the scalar calculation in the descent argument on pp. 489–490. The module does not assert an analytic descent formula for orbital integrals.
