# The geometric level differences

This is the comparison of forms in Arthur, *A stable trace formula I.
General expansions*, §10, pp. 138–141, for a fixed test $f$ and a fixed
finite set $S$ satisfying the support and admissibility requirements.
`LeviLevelComparisonStatement` takes `EndoscopicLevelFormsStatement` as a
premise. The latter provides the auxiliary pairing at $S$, equation (10.12)
and the quasi-split identification of the invariant and endoscopic
differences.

Write $t_M=f_M$ for the given constant terms. Then
`endoscopicProper` and `stableProper` pair the proper Levi coefficients
with $t_M$ and sum with $|W^M_0|/|W^G_0|$. These are the two forms
$I^{E,0}_{\rm orb}(f,S)$ and $S^{G,0}_{\rm orb}(f,S)$ of p. 138, expressed
before passing to the adjoint restriction. The conclusions identify them
with the endoscopic and, in the quasi-split case, stable differences between
the orbital form on $V$ and the elliptic form on the enlarged test. They
also give finiteness of each inner pairing on the chosen constant term.

## Hypotheses

* `LevelTransfers` gives matched auxiliary tests at both sets of places,
  the weight-preserving inclusion of the proper data and the unit transfer,
  product support and vanishing conditions for the auxiliary pairing.
* `GapData.expansion` is the stable expansion of the difference for each
  proper auxiliary group, evaluated at its matched test. The difference
  uses its coefficient at $S$ computed on the original places. The data
  of `pairs` identify each term with the corresponding stable auxiliary
  sum on its orbit, including the endoscopic and Weyl weights.
* `products` specifies the factorization, extension labels and local
  models of `LeviLevelTransfer`. The structures `classes` and `rows`
  identify individual terms under Weyl transport. For a quasi-split
  ambient group the labels also identify the stable values, and each
  proper Levi is assumed quasi-split.
* `localData` supplies the product transfer laws, ramified images,
  elliptic support and Global Theorem 1(b) for each smaller quasi-split
  Levi on admissible indices. The test satisfies the finiteness and
  largeness conditions for the two values of `LeviLevelRows`.
* In the quasi-split case `invariant` is the ordinary invariant trace
  formula input in difference form, with the ordinary proper Levi
  coefficients and the same constant terms.

This step compares forms on one test. The passage to individual basis
coordinates requires separate control of the tests as $S$ grows.
