# Reduction of nested cosocle commutation to near intervals

Weak containment aligns the two intervals on a common weak cuspidal
line. `KPNearNestedHeadCommuteFor` asks for commutation when both gaps
between the corresponding ends are at most one position, given
commutation of all smaller nested pairs.

The proof uses strong induction on total length across all faithful
coefficient characters. A left gap of at least two separates the first
member of the outer segment from the inner segment. Removing that
member preserves weak containment and decreases total length. A right
gap of at least two gives the corresponding reduction by removal of
the terminal member. The smaller nested pair commutes by induction, and
the removed singleton is separated from the inner segment. Singleton
removal then gives commutation of the original cosocles.

The reduction also covers weakly unlinked pairs. At equal cuspidal rank they
are either separated or weakly nested in some order. Unequal cuspidal ranks
give the separated case directly.

This reduction adapts the truncation in Lemma A.7 of Lapid–Mínguez to
the segment cosocles in Propositions 7.2 and 7.4 of Kaplan–Lapid–Zou.
[Lapid and Mínguez](https://arxiv.org/abs/1411.6310), [Kaplan, Lapid, and Zou](https://doi.org/10.1090/ert/659)
