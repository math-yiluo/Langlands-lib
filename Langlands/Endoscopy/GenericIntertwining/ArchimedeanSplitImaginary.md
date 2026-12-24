# A split step at an imaginary parameter

The single-step comparison in AGIKMS v3, §2.1, pp. 36–38, retains a ratio of $L$-values before the Weyl factors are multiplied. This module computes it for a minimal split chart with the pinned normalization of §1.7, pp. 24–25, in the reduction of Theorem 1.8.1, p. 27. It uses the rank-one calculation for §2.6, pp. 52–53. The specialization by regular samples is an analytic implementation of the passage to the tempered parameter.

For one grade $A$, write $D_A$ for the entire reciprocal of its $L$-factor. `GradedFactor.shift` gives the factor at $z+y$ by shifting the two reciprocals by $y$ and $-y$, respectively, and the epsilon factor by $y$. It requires $D_A(1+y)$ and $D_{A^\vee}(1-y)$ nonzero. `gamma_shift` and `inverseArthur_shift` check the translated arguments. `ratio_shift` evaluates the ratio at zero of the shifted grade as `ratioAt` of the original grade,

$$q_A(y)=\frac{D_A(1+y)}{D_{A^\vee}(1-y)}=\frac{L(1-y,A^\vee)}{L(1+y,A)}.$$

Let $K=H/r$ for the diagonal direction $H$ of the chart and $r>0$, and assume $\Re x(H)=0$. Put $y=x(K)$. `preserves_at_imaginary` assumes a minimal pair, the specified Weyl representative, irreducible unitary inducing data, a nonzero continuous inducing form, `CuspidalJacquetExistence`, and `NormalizedIntegral` for $N$. The latter condition follows from `NormalizedBy` for the pinned factor and an integral family when the whole parameter is imaginary, by `normalizedIntegral_of_normalizedBy`. The scalar hypotheses are regularity of the two $L$-factors in the open right half-plane and the strip identity with multiplier $\gamma_A(u(K))$.

The Jacquet existence hypothesis gives everywhere nonzero families on the source and target. The zero Levi is compact, giving the finite dimensionality used in their line tests. `exists_offset` supplies an affine line $\nu$ through $x$ with $\nu(z)(K)=z+y$ and regular samples with $\Re z>0$ tending to zero. Eventually $0<\Re\nu(z)(H)<1$. On these samples the weight is integrable in an open neighborhood, and uniqueness identifies the integral family with the standard operator. The compact-picture equality then expresses the pairing with $N$ through the pairing with that integral. The strip identity gives the multiplier $\gamma_A(z+y)\,A.\mathrm{inverseArthur}(z+y)$ on the normalized pairing. `SpectralStep.product_limit` applied to the shifted grade gives its limit $q_A(y)$, and `whittaker_at_ratio` proves

$$\Omega'_{wx}\circ(q_A(y)\,N(x))=\Omega_x.$$

`real_imaginary` takes $r=1$ and positive measure scale $c$ with $c^2=|a|$. `complex_imaginary` takes $r=2$ and $c=\|a\|$. Both use the indicated compact character with zero radial exponent in $A$, with the imaginary parameter carried by $x$. The single-character strip identities and regularity of the corresponding Weil blocks discharge the scalar hypotheses. The individual ratio remains in the equation.
