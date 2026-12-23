# Support of the signed semisimple coefficients

For a `SignedWordPair` assume the masses cancel at the distinguished
archimedean place and the archimedean transfer matches split scalars.
The following reductions apply to the period before word normalization.

* In `splitSlope_eq` the excess is just $n-1$ times the sum of all the
  ordinary split orbital integrals. The additional sum for pairs with
  coincident powers vanishes by `orbitVanishesAway_split_collision` and
  the comparison of diagonal measures.
* For a height weight, `sum_weight_collision` leaves only the summand
  at the distinguished place. Indeed, `kpJointPlaces` is injective and
  `linearOrbitWeight_normSplit` makes every other summand a single-place
  weight to which the same vanishing lemma applies. `splitCollisionWeight`
  adds these remaining contributions over the exceptional ordered pairs.
  It is independent of the auxiliary finite set. `splitExcess_weight_eq`
  separates it from the $n-1$ multiple of the full weighted sum.
* `elliptic_sum_eq` uses the archimedean factor of the ordinary test to
  restrict the trace-zero sum to locally nonsquare parameters by
  `sum_ellipticSingularRoots_signed`.

With center matching and compatible measures, `semisimpleConstant_signed`
substitutes these last two evaluations into the formula of
`KPJointSignedAffine`. The resulting formula still includes the local
differences at regular powers. It holds for every sufficiently large
finite selection and all associated orbit evaluation data.
