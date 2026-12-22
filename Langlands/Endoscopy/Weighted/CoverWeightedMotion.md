# The covering orbital integral under an action on the centralizer

The ramified case of Waldspurger §5.4 uses invariance of the integral
part of the comparison. `WeightedMotion` gives a criterion on the
connected centralizer and its cover. It consists of a `CoverLieMotion`
and an Iwasawa map realizing the original group automorphism in the
height data of the centralizer.

`weight_map` expresses the restricted twisted weight as the projected
weight of the centralizer heights, using positivity of both systems.
The Iwasawa map preserves each height. `weight` also allows a left
correction by a rational point of the common covering Levi. Its image
in the ambient group belongs to the original Levi by the two
commuting diagrams of subgroup inclusions. Left multiplication by
that image preserves the centered vertices of the twisted weight.

For a `PinnedAlignment.IntegralFamily`, `total` denotes the sum of the
normalized Lie integrals at one representative, multiplied by their
face coefficients. The transfer factor is kept separate. Suppose a
second representative is obtained by the motion on the cover followed
by a rational correction in the common Levi. Using any one twist with
standard original stabilizer measures, `measure_motion` takes both
representatives back to their original orbit charts by the indexing
bijection. The projection and quotient normalizations in the integral
family then give transport of the covering measure.

`total_eq` uses the integral of the restricted twisted weight on each
of the two covering orbits. Expanding these integrals by the face
formula and applying `CoverLieMotion.integral` gives equality of the
two totals. In particular the argument requires no separate
mass-one convention on the stabilizers in the individual faces.
