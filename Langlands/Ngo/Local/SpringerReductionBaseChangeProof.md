# Reduction of a Springer model after scalar extension

`springerReductionBaseChange` proves the comparison in
`SpringerReductionBaseChangeStatement` for an algebraic extension $K/k$
of a finite field. It starts with a projective presentation $N$ over
$k$, its reduction $U$, and a natural isomorphism $\iota$ from the
presented functor on $K$-algebras to the affine Springer fibre.

`SpringerBaseChange.stages` pulls back the stages and their closed
transition maps. For a $K$-algebra $A$, the first projection identifies
points of the pullback stage with points of the original stage on $A$
viewed as a $k$-algebra. Composing the original stage map on these
points with $\iota_A$ gives the new stage map. Every Springer point
comes from a stage by applying $\iota_A^{-1}$, using exhaustivity of
$N$ and lifting the resulting point into the pullback. Projectivity
survives base change.

The same construction gives the point map on $U_K$. The scheme $U$ is
locally Noetherian because it is locally of finite type over $k$.
Since $K/k$ is separable, `SeparableReducedBaseChange.isReduced_pullback`
shows that $U_K$ is reduced. Its structure map is locally of finite type
by base change.

To check the image on an arbitrary test, a factorization over the larger
field through a reduced scheme gives one over the ground field by
composing its structural map with the map of spectra. In the opposite
direction, `projectiveReduction` supplies a reduced projective closed
subscheme of the relevant stage with full support. The map from the
reduced intermediate scheme factors through it by
`BoundedNeighborhoods.lift_closed`. This projective subscheme is locally
Noetherian, so its pullback stays reduced and provides a factorization
over the larger field. This argument allows nilpotents in the test ring.

Thus $U_K$ represents the reduction of the new presentation. The stage
and reduction comparisons are identity isomorphisms on the chosen
pullbacks. If $x$ projects to $y$ on $U$, its Springer point is therefore
$\iota_A$ applied to the point determined by $y$.
