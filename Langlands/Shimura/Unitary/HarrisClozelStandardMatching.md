# Matching the standard test at a single completion

For an unramified chart $c$ over a rational prime and a spherical base-change homomorphism $B$, `unitaryStandardTest c B w i` is the Schwartz–Bruhat function of the image of `completionStandard w i`. That linear test varies the standard element at the CM place $w$ and uses the identity at every other place above the prime.

## Origin and proof

`completionStandard_zero` identifies the linear test at index zero with the Hecke algebra unit. On each completion the zero diagonal index gives the identity double coset. The product of its indicators is the indicator of the linear level by `mem_linearLevel_iff_completion`. Evaluation on coset representatives and injectivity of the rational embedding into the complex numbers give equality in the rational level algebra. Since $B$ preserves the unit, `unitaryStandardTest_zero` is the indicator of the unitary level.

`isMatchingAt_standard` assumes the unitary spherical fundamental lemma, unramifiedness of the CM field at the rational prime and right invariant Haar measures with the respective chart levels of volume one. Suppose the CM tests above this prime are the indicated pullbacks in the splittings of the chart. The equality `divisionPrimeProduct_eq_standard` then identifies their grouped product with the pullback of the linear test. Applying `isMatchingAt_spherical` gives matching on the regular norm fibres with the specified unitary test.
