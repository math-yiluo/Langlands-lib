# Geometric lifts with controlled parameter support

`Twisted.TwistedLiftStatement` localizes the surjectivity built into
`Weighted.LeviTransfers.image`. Work over a nonarchimedean local field of
characteristic zero in the fixed measure coordinates of the Levi transfers.
Let the source and every target be labelled in the same zero-dimensional
Hausdorff space. `LeviParameters` requires the stable parameters downstairs
to be invariant under rational twisted conjugation and the ordinary test
transfers to commute with clopen cutoffs.

For any finite set of labels $S$, a geometric distribution supported over
$S$ is a sum of ordinary transfers of stable geometric distributions
supported over $S$. On each auxiliary group the support condition uses
projection to the group downstairs. In particular the evaluation at a
common regular point lifts with every component supported over the single
label of the point. A fibre may contain more than one rational orbit.

This is a derived localization of the surjectivity part of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, I.5.7–8, pp. 132–138. It isolates the choice of lifts in the
compact support argument of vol. 2, VIII.1.9(2), pp. 954–955, VIII.3.9,
p. 969 and VIII.4.4(4)–(5), pp. 976–977. Geometric surjectivity and
compatibility of the labels are inputs. The conclusion does not require
all rational orbits in any whole fibre to form a finite set.
