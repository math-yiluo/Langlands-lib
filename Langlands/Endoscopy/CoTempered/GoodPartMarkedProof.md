# Constructing the ordinary parameter data of the smaller mark

`goodPartMarked` uses [the construction of the smaller equation](GoodPartStarProof.md) with the supplied highly non-tempered standard module. The two GL dimensions have not changed. Thus the induction models give an HNT realization with the stated inducing multisegment, tempered group and class.

The smaller multisegment is a summand of the original one, so each of its segments satisfies the original tensor formula. `ordinary_at` transports the Weil identification and the tempered class through their equalities and uses the given parameter decomposition to complete the `StarOrdinary` record. The same induction models and occurrence identifications then give `StarMarked`. The character comparisons and the equivalence using the given germ equality follow from `goodPartStar`.
