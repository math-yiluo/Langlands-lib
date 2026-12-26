# Orbital measures on prescribed pure representatives

The ratio of a lift to an orbital basis vector occurs in Arthur,
*A stable trace formula I. General expansions*, §1, pp. 18–19, (1.4).
The ordinary projection in §2, pp. 27–30, (2.4)–(2.6), uses raw
coefficients together with these ratios. The following consequences of
the unipotent projection and normalization results concern the choice of
representatives for ordinary descent in *A stable trace formula II.
Global descent formulas*, §1, pp. 12–13, (1.4).

Given `RawSource`, assume `UnipotentRawProjectionStatement` and finiteness
of the rational unipotent labels at each single place. For a rational
representative with semisimple part one and unipotent orbital label,
`pure_measure` produces a quotient measure and a nonzero ratio realizing
that label. It uses `UnipotentClassStatement` to see ellipticity and
admissibility. Projection then gives some measured representative.
`RationalUnipotentRatioStatement` removes its semisimple part without
changing the ratio, using triviality of the character on bounded elements
outside the exceptional set from the raw source. The class criterion
identifies the two unipotent factors up to local conjugacy in the same
component. `OrbitalRatio.of_class_eq` transports the normalized measure to
the prescribed point. `ratios` chooses such measures simultaneously for
all rational unipotent indices on one component, given the unipotent
boundedness result and inclusion of all infinite places.

With elliptic inputs, `product_eq` applies the projection characterization
at a single unipotent label to two measured rational representatives of
it. Both products of raw scalar and orbital ratio equal the same ordinary
coefficient. This conclusion allows different measures on the two lifts
and does not assert equality of their raw scalars separately.
