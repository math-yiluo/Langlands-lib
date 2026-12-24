# Ordinary unipotent expansion at two sets of places

`CoefficientSystem.Resolved.enlargementOfIntegrals` constructs the
`EnlargementData` of `UnipotentSystemLevels`, including its `expansion`
field for every choice of identity parts. It concerns the ordinary part
of the change of places. The source for the distribution on each Levi
is J. Arthur, *A measure on the unipotent variety*, Theorem 8.1, p. 1269
and the number field discussion on p. 1273. The level comparison follows
the splitting calculation of *A stable trace formula I. General expansions*,
§2, pp. 31–34, using the central projection (2.6) at each level.

## Inputs

Order the proper Levi indices by inclusion. `WithTop` adjoins the ambient
group. `groupAt` and `Level.atLevi` give the actual coefficient case and
its enlargement at every index. The weights are the prescribed positive
Weyl orders. The strict initial interval at the top is equivalent to the
proper indices, including when that type is empty.

For each Levi take a `UnipotentSeries.Pair` of finite rational series
with restriction of labels as in `UnipotentSeriesTensor`. In
`OrbitalLevis.OrdinaryIntegrals` the two raw expansions must agree on
every ordinary test at each Levi, with the stated Weyl weights. The
weighted integrals must split as a sum over intermediate Levis. The
following normalizations and test properties are required.

* For equal Levi indices use the diagonal induction and unit rows of
  `UnipotentSeries.Restriction`. Use the ambient unit and the specified
  tests $t_i$ on proper Levis. For induction from a proper Levi to the
  ambient group, use its weighted row with weight `Y.r i` and the same
  scale. The unweighted orbital integrals of $t_i$ must be nonzero on
  the added factors of the rational classes.
* Induction to the ambient group factors through the diagonal row and
  the original induction matrix. On the original measured orbital
  integrals that matrix must evaluate by constant terms.
* At each Levi every fixed-character test at the original level admits
  an ordinary test simultaneously realizing its original measured
  orbital integrals.

The construction uses membership of the original ambient case in the
resolved system, `LeviData`, `ProductBasis` for all enlargements, and the
stable weights `s`. It needs `UnipotentSeries.FromInvariant` for the
original ambient group and for all enlarged cases. This includes the
integral-level and single-place finiteness hypotheses and the raw
central projection on admissible elliptic unipotent indices.

## Deductions

`raw` gets independence from `UnipotentInterpolationStatement` and the
original test lifts. `indexing` reads the original rational bijections
directly from the series. To prove `both`, use the splitting with equal
endpoints. Only the diagonal term remains and `Restriction.tensor`
identifies its value on the same test with the enlarged measured integral.
For `induced`, insert transitivity, interchange two finite sums and use
the constant-term formula. Thus any chosen constant term and its own
original test lift supply the proper Levi comparison.

`enlargementOfIntegrals` uses `UnipotentSeries.projectsAt` with the
label equivalence, class, central projection and integral projection
statements as hypotheses. The elliptic support assumptions come from
the simultaneous coefficient system. `Restriction.compatible` compares
the two unit factors on every factorization. The preceding test identities
and semisimple support in `LeviData` now allow an application of
`UnipotentDiagonalStatement`, also a hypothesis. The resulting test data
have exactly the constructed raw expansion, so the same rational indexing
applies. This argument does not prove the analytic expansions, their
normalizations, or existence of the required systems of tests.
