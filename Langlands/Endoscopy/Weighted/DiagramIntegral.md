# Integrality of the relative splitting at Frobenius

In the comparison of Waldspurger, *Le lemme fondamental pondéré tordu*,
§5.4, pp. 154–155, the hyperspecial argument uses vanishing of integral
cohomology. This module derives a criterion for the
[matched coefficient](DiagramRefinement.md) over a local field $F$ from
that argument. It concerns a single matched torus.

Let $z$ be the degree-zero part of the [relative cycle](DiagramRelative.md)
obtained by multiplying the group splitting cocycle by the image of the
inverse Lie splitting cocycle. Given a smooth affine integral model with
connected special fibre and equivariant coordinates, `LieSplitting.integralCoordinate`
is the geometric point with coordinate $z(\varphi)$. Here $\varphi$ is
an arithmetic Frobenius lift. The equality `integralCoordinate_eq` identifies
its image in the ambient simply connected group with the quotient of the
pinned products including the discrepancy of conjugators.

Suppose the comparison conjugator is fixed on inertia and the pinned
products there agree. Then $z$ is trivial on inertia. Its regularity and
the local constancy of the group splitting cocycle give a locally constant
cocycle. If the displayed geometric point has integral coordinates in the
model, the [single-value criterion](IntegralPairing.md) places every
$z(\sigma)$ in the image of the unramified integral points.
`difference_integral` maps these points into the ambient group.

`DiagramTorusMatch.normalized_of_frobenius` applies this fact together
with Lang surjectivity for the model. Under the hypotheses of the matched
comparison, including the normalizing cosets, the prime-to-residue-characteristic
period, root characters trivial on units, unit root data, unramified Weil
cocycle and the two valuation conditions, the twisted coefficient times
$\omega$ equals the Lie coefficient at the inverse action of the very
representative used in the refined integral. The model, agreement on inertia
and integrality at Frobenius are hypotheses of this criterion.
