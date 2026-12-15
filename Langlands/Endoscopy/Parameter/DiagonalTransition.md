# A single diagonal replacement in the gamma product

In the proof of AGIKMS, *Local intertwining relations and co-tempered A-packets*, arXiv:2410.13504v3, Proposition 4.5.2, pp. 94–97, the induction replaces $\psi_0$ by $\psi_0^D$. On p. 96 the comparison of actions introduces a quotient with $\widehat\psi_0$ in the numerator and $\psi_0^A$ in the denominator. This module computes its effect on the gamma product, in the form with the remaining summands separated. It works over the nonarchimedean Weil group of the local extension. The calculation does not establish the intertwining operator comparison or a multiplicativity theorem for gamma factors of direct sums.

For a family $X$ indexed by $\mathrm{Fin}(t)$, `diagonalAt X k` replaces $X_k$ by $X_k^D$ in the same dimension. The replacement is tempered and `diagonalAt_diagonalWeil` proves that each infinitesimal parameter is unchanged. No decomposition of $X_k^D$ into irreducibles is required here.

Write $D(A,B)$ for the modified gamma factor of $\widehat A\otimes{}^c\widehat B$ with the same additive character and measure throughout. `transitionRatio` is $D(A,B)/D(A,B^D)$. The latter denominator uses $\widehat{B^D}=B^A$. The numerator of the original `pairRatio` stays fixed because $(B^D)^A=B^A$. Thus `pairRatio_diagonalD` follows by cancellation of $D(A,B)$ wherever it is nonzero. Eventual nonvanishing supplies this cancellation on a punctured neighborhood of every complex point.

With $P$ the product over $i<j$, `pairProduct_diagonalAt` gives the germ equality

$$P(X[k\mapsto X_k^D])=P(X)\prod_{i\ne k}\frac{D(X_i,X_k)}{D(X_i,X_k^D)}.$$

The last product is `transitionProduct`. The proof takes a common punctured neighborhood for all indices, uses symmetry of the original and modified pair ratios when $k<i$, and splits the product over pairs incident to $k$ into the two possible index orders. This counts each other occurrence once even when some parameters coincide. The result concerns punctured germs and makes no pointwise division claim at a pole.
