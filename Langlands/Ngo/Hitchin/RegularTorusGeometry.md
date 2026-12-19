# The regular torus chart gives geometrically connected fibres

Let $J$ be a commutative group over the coefficient scheme $C$, with a
`RegularTorusChart` for an open $U$ of $C$, a toral cover $\pi:T\to C$,
an outer cover $P\to X$, and a character group $M$. Over a test $V\to C$
mapping into $U$ with both lifts, `splitIso` gives an isomorphism of group
schemes
$$
J_V \simeq D_V(M).
$$
Indeed, restrict the chosen frame to every $V$-test. The base change
adjunction and the chart identify the points of the left side with
characters valued in units, the description of points of the right side
in `RelativeMultiplicativeType.pointsEquiv`. Naturality on tests lets
`GroupScheme.isoOfPoints` reconstruct the isomorphism.

Suppose $M$ is finite free over $\mathbb Z$. Then `isSplitTorus` applies
`isSplitTorus_diagonalizable`. If $V$ covers $U$ surjectively, all field
fibres of the group over $V$ are connected because they are split tori.
The square over $U$ is cartesian by cancellation of the restriction
square. `geometricallyConnected_of_frame` now descends geometric
connectedness along the surjection. Finally `geometricallyConnected`
constructs such a $V$ by pulling $P$ back to $\pi^{-1}(U)$, assuming
surjectivity of $\pi$ over $U$ and of $P$ over $X$.

This consequence of the pointwise chart explains why one can work with
the full centralizer over the regular semisimple open in the component
comparison of Ngô, *Le lemme fondamental pour les algèbres de Lie*,
§4.10, pp. 71–72. Proposition 5.5.1, p. 98, uses the identification by a
lift with the fixed torus. Here the chart is an explicit input, and the
argument works over arbitrary schemes with the indicated lifts.
