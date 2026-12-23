# Rational standard integrals along a strict ray

For the standard intertwining families in AGIKMS, Theorem 6.5.1,
Steps 1 and 2, the initial domain must meet the chosen parameter
space. A nonempty domain on the full torus of twists alone does not
guarantee this. The following consequences of Waldspurger IV.1.1
use the actual rational point subgroups of a pair of common-Levi
parabolics in a connected reductive group.

* `BlockOrders.rationalRegion` applies
  `Plancherel.conditionalParabolicIntertwining` to the indicated
  admissible finite-length representation, quotient measure and
  Iwasawa decompositions for the two parabolics. It gives an open
  nonempty root cone for one threshold, with full integral domain
  and rational compact operators. The proof uses `FullRegion.restrict`
  for the inclusion of that cone in its twist-orbit saturation.
* `BlockOrders.rationalRegionAlong` takes a list of norms whose
  common kernel contains the common kernel of the rational norms.
  Suppose the characters on a path indexed by natural numbers
  become $\chi^j \psi$ on inclusion in the full family, for a
  fixed shift $\psi$ and a direction $\chi$ in the strict cone at
  threshold zero. `TemperedIntegral.eventually_region` gives
  membership for every sufficiently large $j$ at the threshold
  just obtained. `BlockOrders.rayRegion` is the preimage of the
  full root cone at that threshold under the inclusion of
  characters of the norm list. It is open by continuity of the
  inclusion. Restriction gives the full domain and rationality
  there with the same quotient measure.
* `BlockOrders.DiagonalChange.strict` supplies the strict direction
  from the block basis and the uniformizer norm tests for a change
  of flag, by `strict_weyl_region`.

These results require the geometric presentations and the indicated
character data. They make no assertion about a denominator at the
specialization point outside the initial region.
