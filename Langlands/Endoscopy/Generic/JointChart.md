# Principal detection on the two models of an ordered split

`JointChartStatement` joins the regular transfer calculation in AGIKMS,
Appendix D.3, pp. 183–188, to the principal tests used in the direct
criterion for Corollary D.1.3. The two factor models in the ordered
comparison also serve as the ordinary germ models for principal
detection.

Fix a packet table, a family of connected packets, transfers \(E\), a
source key and a Whittaker datum. Take an ordered choice \(C\) over a
transfer for that table. In particular the transfer used for \(C\) can
be rescaled while principal matching uses \(E\). Require that both keys
lie in the family and give the product representation data. Assume the
chart, germ, Whittaker, normalization and tensor test hypotheses of
[`ComparisonFamilies`](ComparisonFamilies.md). Here both factor index
types lie in the same universe, as do the two lower orbit index types
and the two levels of Whittaker lattice data respectively. The index
sets and their cardinalities can differ.

For each side require `FactorDetection`. Transport the parameter to
its table key. A singleton on a subsingleton group suffices. Otherwise
`PrincipalOnModel` requires the following data for the given chart and
factor germ model.

* Take a topological group identification with the general linear group
  of the principal transfer, a sequence of nonzero scalars tending to
  zero and scaled ordinary tests. Require orbital realization on that
  model.
* For the projected principal matching relation and projected regular
  chart, require `AdjointTests` and `Detects` for the transported twisted
  distribution as in [`PrincipalCounts`](PrincipalCounts.md).

Then `RepresentativeTests` of [`DirectCorollary`](DirectCorollary.md)
holds for \(C\). This constructs the regular comparison with finite
representatives and the associated principal tests. Character identities
are separate inputs of the corollary.
