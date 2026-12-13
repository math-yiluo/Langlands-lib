# Products of test functions and measures at a place

Let a continuous group isomorphism identify the local points of an affine, locally finite type group scheme over a number field with a finite product of topological groups. `primeProductTest` multiplies the coordinate functions in this chart. The product is locally constant and compactly supported if each factor is. `primeProductTest_eq_mul` isolates any chosen coordinate and leaves a product over the remaining indices.

For Borel factors with chosen Haar measures, `primeProductMeasure` transports the product measure through the inverse chart. Assuming right invariance of adelic Haar measure, `primeProductMeasure_haar_rightInvariant` proves that the transported measure is Haar and each chosen factor measure is right invariant.

## Origin and proof

These constructions specialize product tests and Haar transport to the local points used for finite-place trace comparisons. The two test conditions follow from `isLocallyConstant_chartProduct` and `hasCompactSupport_chartProduct`. The factor identity uses `Finset.mul_prod_erase`. The local chart gives the separation, countability and local compactness properties needed for the product measure. Transport through the inverse isomorphism preserves the Haar property. Applying `splitProductMeasure_rightInvariant_factors` to the singleton place supplies local right invariance. Transfer to the product and apply `isMulRightInvariant_of_pi` with compact identity neighborhoods of positive finite measure to obtain right invariance on the factors.
