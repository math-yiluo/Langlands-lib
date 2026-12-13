# A split pair in finite test families

`IsSplitChartPair` identifies three entries of the finite test families at a split place of the real subfield. For a chosen place of the CM field the first function is read in its division chart. The conjugate function uses the local involution followed by that chart. The unitary function is their convolution in the chart, using the specified Haar measure and the identification with the first component.

## Origin and proof

The construction applies `HarrisClozelSplitChartMatching` to the functions used in `HarrisClozelFiniteProducts`. Pulling the Schwartz–Bruhat functions and their convolution back through homeomorphisms gives local constancy and compact support for the three entries. With the measure-preserving hypotheses for the involution and chart, `IsSplitChartPair.matching` gives stable matching at this factor for regular rational unitary elements. Indeed `finiteDivisionProduct_split` identifies the CM product with `splitChartProduct`, so `isPlaceFactorStableMatching_splitChart` applies.

When the two functions are the factors of `SplitDivisionExceptionalTests`, `regularSupport_of_splitChartPair` proves regular twisted norm support on the division side and regularity of all contributing unitary points. It assumes the two adelic factorizations with the chosen rational prime retained and the specified finite unitary product at that prime. Both CM places lie over the same retained prime. `primeProductTest_eq_mul` isolates the chosen convolution, which evaluates at `splitUnitaryProjection`. The remaining product is the extra factor allowed by `SplitDivisionExceptionalTests.regularSupport_pair`.
