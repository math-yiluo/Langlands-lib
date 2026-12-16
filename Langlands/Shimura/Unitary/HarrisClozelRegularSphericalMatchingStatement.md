# Regular matching for the local Harris–Clozel tests

`RegularSphericalMatchingStatement` joins two implications in the namespace
`Langlands.Shimura.HarrisClozel`. They use a central simple unitary datum over
a CM extension with division algebra, a rational prime, an unramified chart,
and right invariant Haar measures giving volume one to the division chart
level and the unitary level respectively.

* `IsMatchingAtOfUnitaryRegularStableMatchingStatement` takes arbitrary unitary
  and linear spherical Hecke elements `f` and `φ` with
  `UnitaryRegularStableMatching c f φ`. The division group test is
  `sphericalDivisionFunction D p c φ`, the complex linear test pulled back
  through the division chart. It matches `complexHeckeFunction f` in the
  sense of `IsMatchingAt`.
* `IsMatchingAtSphericalOfRegularStatement` assumes
  `UnitaryRegularSphericalFundamentalLemma` and that the prime is unramified
  in the CM field. For every `UnitarySphericalBaseChange c` denoted by `B`
  and every `φ` in the linear spherical Hecke algebra it asserts the same
  matching with `f = B.hom φ`.

These are derived variants of `isMatchingAt_of_unitaryStableMatching` and
`isMatchingAt_spherical` in `HarrisClozelSphericalMatching`. The regular
hypotheses suffice because `IsMatchingAt` tests only regular rational unitary
elements and supplies a point of each twisted norm fibre under consideration.
`isUnitaryRegular_chartDiagonalUnitaryPoint` gives regularity in every chart
component. The conclusion retains all fibre representatives, conjugators and
compatible measures. It makes no assertion about singular classes or empty
fibres.
