# Twisted trace of an integrated product test

Let $\pi$ be a topologically irreducible unitary action of a finite power
$G^I$ with continuous orbit maps. The coordinate action at $i$ is its
restriction to the copy of $G$ supported at $i$. `coordinateTest` integrates
that action against $f_i$ for the measure $\mu_i$, using `MultiPlace.integrate`
which gives zero for a nonintegrable function.

`integrated_product_trace_ne` assumes a bijective bounded operator $Y$ and
a `TwistedOccurrence` for each coordinate action, its test and $Y$. For
the product measure and the test $z\mapsto\prod_i f_i(z_i)$, the integrated
operator $T$ is trace class and $\operatorname{tr}(TY)\ne 0$.

## Origin and proof

This is a consequence of `JointlyIrreducible.trace_ne` and product integration.
Reindexing by a finite ordinal preserves the product measure by
`measurePreserving_piCongrLeft`. Apply `integrate_equiv` and
`integrate_finProduct` to write $T$ as the ordered product of coordinate
tests. A subspace stable under all coordinate actions is stable under the
whole group by induction on the support of an element. Distinct coordinates
commute, and `commute_integrate` gives the corresponding commutation for
tests. Thus the joint trace theorem gives trace class of $TY$ and nonzero
trace. The bounded inverse theorem supplies a continuous inverse to $Y$,
so `isTraceClass_precomp` gives trace class of $T$.
