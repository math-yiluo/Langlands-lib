# Applying the transfer at arbitrary inducing parity

`GoodPartApplicationStatement` is the application of [the good-part reduction](GoodPartReduction.md) in AGIKMS, Lemma 7.1.1, pp. 119–120. It makes the change in the induction variable explicit. Begin with the selected highly non-tempered summand of a one-block induction, including its ordinary standard data and packet coordinates. When the inducing parameter has a nonempty half of other type, assume `GoodPartModels` for that mark. These data consist of the removed GL model and block and segment coordinates, the catalog range and trace conditions, and the induction hypotheses at the smaller presentations and at the exceptional split plane. Their mathematical content is described in [the reduction](GoodPartReduction.md) and [the endpoint calculation](GoodPartEndpoint.md).

The three possible conclusions are as follows.

* The inducing key already has good parity. This case requires no model for induction by a degree-zero GL parameter.
* There is a `GoodPartImage` with **strictly smaller** inducing standard dimension. Its distinguished GL block is unchanged, its inducing parameter has good parity, and the two scalar equations are equivalent. The image includes the actual packet occurrences, the standard module shift, the virtual parameter and quotient comparisons, and the pairing identities.
* At Arthur length one and zero good dimension the direct calculation gives the original equation, the standard shift, equality of the matching pairings, equality of the inducing L-classes, and the unit quotient germ.

The strict inequality strengthens the dimension bound of the reduction by using positivity of the dimensions of the discarded blocks.
