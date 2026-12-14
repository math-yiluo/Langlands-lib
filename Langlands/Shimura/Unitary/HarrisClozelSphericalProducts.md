# Spherical products over a rational prime

`divisionPrimeProduct` groups the CM tests above one rational prime through the intermediate places of the real subfield. Its two products are those used in the trace comparison under restriction of scalars.

`divisionGoodLevels_component` derives the local inclusion of levels from `HasCompatibleDivisionLevels`. Extend a point of the rational division group at the given prime by the identity elsewhere. Pull the resulting adele back to the division group over the CM field. The adelic hypothesis applies there, and `finiteDivisionFactors_atPlace` identifies each local coordinate.

`isRationalLevelTest_divisionPrimeProduct` now applies the product and pullback properties of rational level tests twice. The intermediate level is the inverse image of the product of CM levels. This argument uses only the forward inclusion of levels outside the selected set of primes.

At a good prime `exists_matching_unitaryLevelTest` transports an arbitrary rational level test to the linear group through the chart. The open linear level gives a rational Hecke element. Assuming spherical base change existence and the spherical fundamental lemma, `isMatchingAt_spherical` gives the matching test on the unitary group with the specified volume-one Haar measures. The unitary chart level is compact and open, so this test is a locally constant rational level test. This is a derived local step for extending the test family.
