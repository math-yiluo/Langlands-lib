# Local matching with proportional traces in rank two

`kpRankTwoLocalMatching` proves the [local matching theorem](KPRankTwoLocalMatching.md)
by applying the [trace comparison](KPRankTwoLocalMatchingReductionProof.md) to three
geometric results.

* `kpRankTwoOrbitalTransfer` supplies a linear test with the required regular
  orbital integrals for each covering test.
* `kpGoodRegularSupport` gives the support criterion used to restrict the
  covering character calculation to regular powers in rank two.
* `kpWeylTorusPowerIntegral` changes variables along the power map on each
  rational torus in the Weyl formula.

The comparison applies the character lift identity to these same orbital
integrals. If the linear Haar measure is $a$ times the pushforward of the
covering Haar measure, the proof uses the scale $a/|n|_F$ multiplying the
covering trace. This scale is nonzero and independent of the test.
