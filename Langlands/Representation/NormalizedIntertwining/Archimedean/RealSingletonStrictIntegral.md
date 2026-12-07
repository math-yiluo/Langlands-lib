# The strict real adjacent singleton integral is nonzero

Let the blocks `π_k` over `ℝ` have size one and satisfy the character model hypotheses for real character data `d_k` (a sign parity and an exponent `e_k`): the function `g ↦ χ_k(g)` belongs to the space of `π_k`, and every compact-finite vector `v` of `π_k` satisfies `v(g) = χ_k(g) v(1)`. Let `j = i + 1` and `Re(s_i − s_j + e_i − e_j) > 0`.

`real_adjacentSingleton_intertwiningIntegral_ne_zero` shows that every map satisfying the defining integral of the adjacent swap, for any additive Haar measure, is nonzero, and `exists_real_adjacentSingleton_intertwiningIntegral_ne_zero` gives such a map. The test vector comes from `realSingletonTestPolynomial d σ = ∏_k X_{k, σ k}^{parity_k}`.

Mœglin–Waldspurger define `M` and `N` on p. 607 and on pp. 608–609 invoke the strictly ordered case of property (2) for `N` and use it in the general argument. This real rank-one result is a derived input to that strict case, not a statement of the article. [Mœglin–Waldspurger, §I.1, pp. 607–609](https://www.numdam.org/articles/10.24033/asens.1595/)

The test polynomial selects one matrix entry in each row, using the adjacent transposition to choose its column. The sign parity of the row's inducing character determines the power. The real triangular decomposition extends this polynomial to a vector in the induced space with the prescribed characters and exponents.

On the adjacent rotation, the selected entries in the swapped rows are the sine and its negative, and the remaining selected entries are one. In the signed chart, the integral at the identity is thus a nonzero constant times the line integral of \((1+x^2)^\beta\), where \(\beta\) is minus one half of the effective exponent difference plus one and the two parities, all inside the parentheses. The strict condition implies \(\operatorname{Re}\beta<-1/2\), so `PartialSqIntegral.lineIntegral_ne_zero` applies. The unique inversion coordinate transports the product measure to the given additive Haar measure, whose positive scalar relative to Lebesgue measure preserves nonvanishing.

The rank-one convergence bound gives an intertwining map satisfying the integral. The test vector shows that every such map is nonzero.
