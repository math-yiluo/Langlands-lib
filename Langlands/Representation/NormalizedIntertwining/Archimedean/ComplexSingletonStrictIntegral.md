# The strict complex adjacent singleton integral is nonzero

Let the blocks `π_k` over `ℂ` have size one and satisfy the character model hypotheses for complex character data `d_k` with exponents `e_k`: the function `g ↦ χ_k(g)` belongs to the space of `π_k`, and every compact-finite vector `v` of `π_k` satisfies `v(g) = χ_k(g) v(1)`. Let `j = i + 1` and `Re(s_i − s_j + e_i − e_j) > 0`.

`inducedKFinite_complexSingletons_eq_standard` identifies the compact-finite induced space with the compact-finite functions of the complex standard module of the shifted characters. `complex_adjacentSingleton_intertwiningIntegral_ne_zero` shows that every map satisfying the defining integral of the adjacent swap, for any additive Haar measure, is nonzero, and `exists_complex_adjacentSingleton_intertwiningIntegral_ne_zero` gives such a map.

Mœglin–Waldspurger define `M` and `N` on p. 607 and, on p. 608, refer to the strict normalized case and to the factorization into elementary operators. This complex rank-one result is a derived input to that strict case, not a statement of the article. [Mœglin–Waldspurger, §I.1, pp. 607–609](https://www.numdam.org/articles/10.24033/asens.1595/)

The singleton induced carrier agrees with the complex standard module of the characters after shifting their exponents. The Library's `ComplexSwapJacquet.strictSwapIntegral_ne_zero` proves nonvanishing for that carrier in the ordinary adjacent swap chart. The signed representative in the block integral adds a diagonal factor. Character covariance rescales the value by the nonzero inducing multiplier of this factor.

The unique inversion coordinate transports the product measure to the given additive Haar measure. Its positive scalar relative to Lebesgue measure preserves nonvanishing. The rank-one convergence bound and covariance of the integral give the asserted map, and evaluation at the identity transfers the nonzero functional to that map.
