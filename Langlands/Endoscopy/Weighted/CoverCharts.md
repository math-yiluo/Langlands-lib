# Projection on the double cosets of the connected centralizer

In Waldspurger, *Lemme fondamental pondéré pour l'endoscopie tordue*,
§4.4, pp. 144–146, the index $a$ records a rational class after passage
from the connected centralizer to the simply connected cover of its
derived group. The integral on this class uses the projected point
$\operatorname{Ad}(a^{-1})Y$ in the simply connected summand, with the
same discriminant factor as $Y$ in the connected centralizer.

Write $D$ for the connected centralizer and $j$ for the map of its
simply connected derived cover. `CentralizerPoint.closed_incl` exhibits
$D$ as a closed subgroup by first taking the fixed subgroup and then its
identity component. The induced map on rational points is a closed
embedding. The ambient bound in `TwistedLeviModel` thus restricts to $D$
by the split torus and tangent dimension comparison for closed subgroups.
`CentralizerCover.TorusModel.exists_projection` applies
`RationalLie.CoverLieProjectionStatement` as a hypothesis with this bound.
The integral morphism is the one on the chosen torus model of the cover.
Its level agrees with the original covering level, which by definition
is the inverse image of the centralizer level.

The predicate `CentralizerArrangement.CoverCells.Heights.Measures.Lifts`
compares a rational Levi orbit to its proposed lifts in the covering Levi.
For every Levi transporter $g$, the difference between
$\operatorname{Ad}(r(g))Y$ and the image under $dj$ of the proposed
lift must commute with the whole Lie algebra of $D$. Here $r$ includes
the Levi points in $D(F)$. `lift_iff` identifies this condition with
exact equality after projection, by subtracting and applying the left
inverse of $dj$ with its prescribed kernel.

Given `Lifts` and such a projection, `chart_point` applies the equality
at the inverse transporter selected by the orbit refinement.
`chart_stabilizer` then uses equivariance and injectivity on this orbit
to identify the stabilizer upstairs with the inverse image under $j$ of
the conjugated stabilizer. Finally `chart_discriminant` applies
`projected_discriminant` using the injectivity of $dj$ and centrality
of the discarded component. These conclusions concern the representative
and the two stabilizers. The equality of the normalized measures is a
separate assertion.
