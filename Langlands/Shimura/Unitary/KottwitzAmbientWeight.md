# The common multiplier comparison by weighted Hecke sums

`WeightedIdentity` compares finite sums over the support of two rational Hecke elements on a similitude chart. Each coefficient is multiplied by the product of the normalized Iwasawa weights of a coset representative in the relative groups. The upper weights use characters pulled back by the torus norms. This is a finite sum criterion for the spherical comparison in the setting of Clozel (1990, §6.1).

`ambient_of_weighted` uses restriction of double cosets to lift both Hecke elements to spherical test functions on the products. It expands each lift into a finite sum of tensors. For any tuple of unramified characters, `productWeight_integral` evaluates the sum of products of Satake transforms as an integral on the product group. The chart subgroup is normal and each level has volume one, so `ChartLift.integral_mul_weight` evaluates this integral by the corresponding weighted sum. The resulting equality of Satake expressions allows `RelativeProduct.matching` to apply the assumed relative matching theorems to the tensor expansions.

`matchingExtensions_of_weighted` specializes this construction to the two isomorphisms for the Kottwitz chart with common multiplier and uses their level comparisons. It assumes the weighted identity and matching for norm pairs in each relative group.
