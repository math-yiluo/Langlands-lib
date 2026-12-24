# A regular normalized integral on a split wall

This is a specialization argument for the single split root in AGIKMS v3, Theorem 1.8.1, p. 27. It uses the pinned normalization of §1.7, pp. 24–25, the coefficient comparison of §2.1, pp. 36–38, and the rank-one reduction of §2.6, pp. 52–53. The approach through an open dense set is a way to implement specialization in the compact picture.

Let $H$ be the diagonal direction of `SplitRadical`, let $r>0$ and put $K=H/r$. For one grade $A$, `NormalizedIntegral` requires $N$ to be regular at $x$ and a meromorphic family $J$ to realize the unnormalized integral with the chart quotient measure on its initial domain. On the common regular domain of $N$ and the scaled family, equality on compact-picture $K$-finite vectors is required with

$$u\longmapsto \big(A.\mathrm{inverseArthur}(u(K))\big)^{-1}J(u).$$

Here finiteness refers to the maximal compact subgroup. No regularity of $J$ at $x$ is required.

Assume a minimal pair, the given Weyl representative, an irreducible unitary inducing representation, a nonzero continuous inducing form, `CuspidalJacquetExistence` and $x(H)=0$. In `preserves_of_regular` the additional scalar inputs are the strip identity for $\gamma_A(u(K))$ and equality of the two $L$-denominators at one. Minimality gives discrete series on the compact zero Levi and finite dimensionality. The Jacquet existence hypothesis supplies two everywhere nonzero families. `exists_approach` gives an affine line through $x$ with wall coordinate $z$ and a sequence $z_n\to0$ with positive real part on which both compact pictures are defined. Eventually $0<\Re u_n(H)<1$ for $u_n=\nu(z_n)$. The open positive half-plane is contained in the integrability region by `integrable_weight`, so uniqueness identifies $J(u_n)$ with the standard operator. Injectivity of flat transport converts compact-picture agreement to equality on the transported test vectors.

The strip identity now has scalar $\gamma_A(z_n)A.\mathrm{inverseArthur}(z_n)$ in front of the normalized pairing. The denominator equality makes its limit one. `whittaker_of_limit` passes to $x$ using regularity of $N$, analyticity of the Jacquet families along the line and the compact tests. This proves `PreservesJacquet`, including $\Omega'_{wx}\circ N(x)=\Omega_x$.

`real_regular` and `complex_regular` discharge both scalar inputs for the single character with zero radial exponent and the specified compact character, using `real_coefficient` and `complex_coefficient`. The real case uses $r=1$ and positive scale $c$ with $c^2=|a|$. The complex case uses $r=2$ and $c=\|a\|$. These results assume a normalized family satisfying `NormalizedIntegral`.
