# Comparing the original connected centralizer with its twists

Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.4,
pp. 153–155, compares common representatives at the contributing
twists. For one such twist, `Attached.conjugator` is the geometric point
corresponding to $y=td$, with $t$ the representative and $d$ the
correction in the neutral centralizer in `DiagramIntegralTwist`.
The representative of the torsion point is unchanged by this correction.

`coordinate` recovers the Levi coordinate of the torsion point from
one integral row. The ambient chart is injective on points of the twisted
space, the left action is free, and the rational Levi homomorphism is
injective. This identifies the coordinate of the attached point with the
one of the row. Given the original coordinate, `conjugates` then expands
the twisted conjugation formula, replacing right translation at the
origin by its prescribed automorphism. In coefficient points the result
is $yx=x'\delta_M(y)$, with $x'$ the coordinate at the twist.

`inner` checks that the rational automorphism of the Levi in the integral
diagram becomes conjugation by $y$ upon base change. It uses density of
rational points of the smooth group over the separably closed field and
the prescribed action on coefficient points. The two inclusion squares
in the original group now give the conjugation square. Applying
`CentralizerPoint.Conjugates.aligned` proves `aligned_large`, the geometric
comparison over the large Levi in the matching coordinates.
