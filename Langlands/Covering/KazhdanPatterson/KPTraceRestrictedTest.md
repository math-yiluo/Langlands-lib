# Restricted products of local tests

Let $X$ be the restricted product of spaces $R_i$ relative to subsets $U_i$.
`kpTraceRestrictedTest` takes the finite product of the values $f_i(x_i)$ at
a point of $X$. Assume $f_i$ equals one on $U_i$ for all but finitely many $i$.
Then only finitely many factors at any given point differ from one. On each
piece where membership in the levels is imposed on a fixed cofinite set, a
single finite set of indices suffices throughout the piece. Consequently the
product is continuous when all local functions are continuous.

`kpTraceRestrictedTest.compact_box` gives compactness of the product of compact
sets $K_i$ contained in $U_i$ for almost all $i$. The proof maps the ordinary
compact product into a single piece of the restricted product and then into
$X$. Taking $K_i$ to be the local topological supports gives compact support
of the product under this containment hypothesis in Hausdorff local spaces.

For use in normalizing central averages, `kpTraceRestrictedTest.reference`
pulls a product of real nonnegative functions back by a proper map. If all
factors are nonzero at the coordinates of the image of one point, the product
is nonzero there. Its integral is positive for a measure positive on open sets
and finite on compact sets. Passing to complex values gives a continuous
compactly supported reference function with nonzero integral.
