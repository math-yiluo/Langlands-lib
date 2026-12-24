# Lifting and placing the chart torus

Let $K$ be the separable closure of the local field $F$. Suppose
`h : C.Subsystem S j` for a chart $C$ of $G$ and an inclusion $j:H\to G$.
The construction `h.placement` supplies the torus square required by
`Chart.Placement` in `FacetSubsystemPlacement`. Thus `h.placement.chart h`
uses the given group $H$, and `h.placement.restricts h` compares its
coordinates along $j$ itself.

## From points to a subgroup

Write $i:T\to G_K$ for the chart torus, including the conjugation in the
chart. The hypothesis `h.torus` concerns coefficient points. The equivalences
`AffineWeil.sectionsCoeffEquiv` and `Lie.affineBaseChangeEquiv` identify
the images of sections with these coefficient points. Their naturality,
together with `Chart.point_eq`, gives $i(T(K))\subseteq j_K(H(K))$.

The split torus is smooth over $K$, hence reduced, and its rational
points are dense because $K$ is separably closed. As $j_K$ is a closed
immersion, `SubgroupFunctor.range_le_of_dense_rationalPoints` gives
containment of the full subgroup functors. Now `IsMaximalSplitTorus.lift`
applies to the maximal split torus $i$. The result `h.torusLift` consists
of a maximal split torus $a:T\to H_K$ and the equality $j_K\circ a=i$.

## Any chosen pinning

For a Galois pinning $p$ of $H$ over $K$, write $b:T_p\to H_K$ for its
split torus. Connected reductivity supplies smoothness and connectedness
over $K$. By `smoothMaximalSplitTorusConjugacy` there are $g\in H_K(K)$
and an isomorphism $e:T_p\to T$ with
$\operatorname{Int}(g)\circ b=a\circ e$. Therefore

$$
j_K\circ\operatorname{Int}(g)\circ b\circ e^{-1}=i.
$$

`h.placementWith p` stores $g$ as a coefficient point, uses $e^{-1}$ as
the torus comparison, and retains $p$ by definition (`placementWith_p`).
Choosing `GaloisPinningData.ofSeparableClosure` yields `h.placement`.
These constructions use only the group and torus conditions of the
subsystem. Its condition on the Lie image enters in `Placement.chart`.
