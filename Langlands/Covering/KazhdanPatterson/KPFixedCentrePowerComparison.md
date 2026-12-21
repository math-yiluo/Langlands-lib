# Regular power and small tests with common central measures

`HasKPPowerComparisonTests` records two families of `KPComparisonPair` for one choice of the central measures and scalar character.

* Away from the first auxiliary place, every covered test supported over regular powers is allowed, with support over regular elliptic powers required at the second auxiliary place. Its ordinary partner is the star pullback.
* Away from both auxiliary places, every covered test supported in a single sufficiently small neighbourhood of the identity is allowed.

`exists_kpPowerComparisonTests` chooses the covered central Haar measure given the ordinary scalar Haar measure. The choice works for all faithful coefficient characters and all scalar characters with open kernel. The hypotheses are positive rank, a nonarchimedean local field of characteristic zero containing the required roots of unity, a local splitting, the Hilbert pairing or its inverse, and the twisted diagonal formula.

For the first family use `kpRegularStarPullbackTest`. Projection to a power implies the determinant condition. When the covered support is over elliptic powers, a nonzero ordinary value requires some coefficient translate of the star to meet this support. The power is then regular elliptic, so its root is regular elliptic. Both orbital vanishing and the pointwise conditions at singular elements follow from these support statements.

For the second family intersect the neighbourhood from `kpSmallCentralMatching` pulled back by projection with the open determinant power subgroup. If the covered central measure supplied there is $a$ times the one chosen for the first family, apply small matching to $a^{-1}u$. The central average is that of $u$ for the chosen measure, so $u$ itself is the covered test in the resulting pair.

## Consequences for local traces

`HasKPPowerComparisonTests.dominating` takes any finite set of covered tests at an unrestricted place. Choose a compact open subgroup inside the small neighbourhood for which all these tests are bi-invariant. Its normalized indicator occurs in a comparison pair. The trace on any admissible representation is the dimension of the fixed space. If one of the given tests has nonzero trace, the fixed space is nonzero by the corner trace formula.

`HasKPPowerComparisonTests.finite` concerns admissible representations with a common central character and weights whose nonzero norms have a positive lower bound. Assume summability of the weighted traces of the covered tests of every comparison pair at a place other than the first auxiliary place. The first family gives this summability on all tests over elliptic powers. By `IsKPEllipticPeriod.finite` only finitely many of the weighted traces on a fixed periodic coset of that kind are nonzero.
