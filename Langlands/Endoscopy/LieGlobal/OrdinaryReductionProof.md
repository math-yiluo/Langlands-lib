# Proof of the ordinary reduction

`ordinaryReduction` proves [the reduction to relative factors](OrdinaryReduction.md).
It is the finite-sum argument behind §1.4(i) and the reference pair in
§2.3 of Waldspurger, *Le lemme fondamental implique le transfert* (1997),
pp. 156 and 160–162.

`ordinaryReps_nonempty` assembles the four kinds of representatives.
At a fixed row \(y\), take representatives of its forward fibre and its
stable class. At \(z\), first choose a transversal of the whole reverse
fibre. Each point in it belongs to that fibre, so `OrdinaryFinite`
supplies a stable-class transversal at this point. This constructs the
dependent family of denominators in the reverse sum.

`ordinaryOfNoImage` uses support to show that every factor is zero.
Both sums vanish for every presentation. Their existence still uses the
previous construction.

For a reference image pair, `ordinaryRatioAt_iff` takes the fixed
denominator out through the products and finite sums on both sides.
This works with the reciprocal cardinalities still inside the reverse
sum. Support implies that the common denominator is nonzero, so division
by it is injective. No cancellation of a Weil index or orbital sum is
needed.

Thus the original identities imply the relative ones for every
reference. Conversely, if there is an image pair, `ordinaryOfOneReference`
uses the relative identities for just that pair and the existence of
presentations to recover `OrdinaryComparison`. Otherwise apply the
no-image case.
