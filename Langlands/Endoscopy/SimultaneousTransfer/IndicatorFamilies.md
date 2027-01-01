# Local indicators for all simultaneous test equations

Let $Z$ be a nonarchimedean local family in characteristic zero. Fix the
row laws, geometric compatibility of the family, and slice variation for
each elliptic coordinate. `LocalFamily.indicators_iff_full_auxiliary`
proves an equivalence between the following two conditions.

* `IndicatorConditions` holds. At each elliptic coordinate, small
  compact clopen indicators on the singular source set admit ambient
  representatives with individual matches. For each relevant Levi
  occurrence, at a lower row projecting outside the ambient strong locus,
  small indicators on the associated singular fiber admit representatives
  whose lower sum on the constant term is a cluster value along common
  rows. Both assertions use `LocalIndicators`, so the neighborhood bound
  may depend on the point.
* Every source Schwartz–Bruhat test admits a compatible family of
  auxiliary test functions satisfying all elliptic matching equations and
  all proper matching equations. For each proper source Levi the same
  normalized parabolic integral serves for all occurrences over it.

The proof first uses `existsMatches_iff_indicators` to obtain the
elliptic transfers. For any compatible family solving the elliptic
equations, `match_eq_transfer` determines its elliptic classes.
Compatibility then determines each relevant coordinate by restriction.
`proper_iff_pair` rewrites the shared parabolic equations as equations for
these restrictions. The forward direction identifies any given parabolic
test with the one produced by `SourceLevi.onTests` using pointwise equality.
The converse chooses this test once for each Levi and uses coverage of
all proper coordinates by the relevant occurrences.

Now `solves_iff_fiberCluster` supplies precisely the restriction equations
on all source classes. In the sufficient direction, `indicatorFamily`
uses `domainTests` on the full source quotient to give a **linear** choice
of auxiliary functions. `indicatorFamily_spec` verifies all the equations.
Necessity requires only pointwise witnesses. Their elliptic components give
individual transfer, and the proper equations give restriction on all
classes by surjectivity of the source quotient map.

This is a derived criterion for the simultaneous transfer and Levi
equations of Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, I.4.11(i), pp. 95–96. It requires neither lower slice variation
nor transfer on every lower source class. It does not establish the
indicator hypotheses in general, injectivity, or that every compatible
family lies in the image.
