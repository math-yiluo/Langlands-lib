# Stable cuspidality after a change of auxiliary data

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, I.2.5–6, pp. 38–40, discusses transitions for auxiliary data.
The use here is the comparison of stable cuspidal summands in I.4.12
(2), p. 97, with the stable restrictions of I.3.1, pp. 57–58.
The argument derives a pullback criterion using regular evaluations.
The two auxiliary groups and their central characters may differ.

`StableSpace.Change` from `Y` to `V` consists of a transition on
tests, an isomorphism of the downstairs twisted charts, and the
compatibilities in `Transition.Aligned`. With the descent laws,
`Change.equiv` is the linear equivalence on stable quotients supplied
by `Transition.Aligned.descent`. Its evaluation identity on a paired
row multiplies the value for `Y` by the transition unit.

`EllipticAt.of_iso` pulls ellipticity back along a group isomorphism
intertwining the twisted adjoint actions. A fixed cocharacter maps to
a fixed one, and centrality pulls back by the inverse isomorphism.
This applies both to the downstairs chart change and to rational
conjugation. Thus if the image of a class belongs to `V.elliptic`,
each nonzero evaluation at a paired point of `Y` projects to an
elliptic point by `Change.paired_elliptic`.

`Change.restrict_zero` handles the fact that the paired locus is
known to be dense in the ambient regular space. Its intersection
with a particular Levi chart need not be given as dense there.
Suppose a common regular row of that chart has nonzero evaluation.
Local constancy gives a neighborhood where this persists.
`LeviCoordinates.near_image` gives a second neighborhood in which
every point is rationally conjugate into the upstairs chart.
Choose a paired row in both neighborhoods. Its projection is
elliptic by the preceding argument. Projection commutes with
conjugation and with the two Levi inclusions, so this contradicts
`LeviCoordinates.not_elliptic` for the proper downstairs chart.
Separation by common evaluations now gives zero restriction.

`Change.pullback_cuspidal` applies this to all relevant and irrelevant
restrictions of an elliptic coordinate when their downstairs charts
are proper. The input condition on the class in `V` can be obtained
from `StableSpace.Covers.le_elliptic`.
`Change.Respects` asks for an intertwining identity modulo the stable
kernel on tests for each symmetry of `Y`, with some symmetry of `V`.
`Change.pullback_fixed` descends this identity by surjectivity of the
class map, proving fixedness after pullback. Neither conclusion needs
an image theorem for endoscopic transfer.
