# The two factor tests determine the product coefficient

`tensorCoefficient` uses `tensorGerm` to construct a single expansion
before choosing a regular orbit or Whittaker datum. By the definition of
`tensorGermData`, the coefficient at the pair of orbits is the product
of the two factor coefficients.

Apply `ordinaryCoefficient` to each isolated orbit using the corresponding
lattices and proportionality hypothesis. The two factors become indicators
of the existence of a nonzero Whittaker functional. The first part of
`productStrong` identifies existence for the product with the conjunction
of these two propositions. Splitting on the first proposition shows that
the product of the indicators is the indicator of the conjunction.
