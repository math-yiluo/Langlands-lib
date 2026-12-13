# The even-degree sign in rank two

`kpRankTwoTraceSign` proves `KPRankTwoTraceSignStatement`. Suppose $F$ is a characteristic-zero nonarchimedean local field, $n$ is positive and even, $g\in\mathrm{GL}_2(F)$, and $g^n$ is regular semisimple. Then the [star sign](MetaplecticStarMap.md) satisfies

$$
  u(g)=(-\det g,\operatorname{tr}g)_F,
$$

where the right side is the quadratic Hilbert symbol expressed by `kpQuadraticEntrySign`. This specialization of the spectral formula is useful in [orbital transfer](KPRankTwoOrbitalTransfer.md) because local constancy in these two arguments is independent of the splitting type of the characteristic polynomial.

## Calculation

The only increasing pair of indices is $(0,1)$, so `kpRootSumDiscriminant_fin_two` identifies the determinant on skew matrices with the trace $t$. By `kpStarSignNonvanishing` this is nonzero. Write $\chi(X)=X^2-tX+\det g$. For a normalized irreducible factor $P$ of $\chi$ let $x$ be the class of $X$ in $E=F[X]/P$. The product of the root norms, with multiplicities, is $\det g$ by `BlockStar.spectral_matrix`. Thus every $x$ is nonzero.

Subtracting $\chi(x)=0$ gives $\chi(-x)/(2x)=t$. The lemma `trace_factor` applies symmetry and the norm projection formula `BlockStar.symbol_norm` to obtain

$$
 (x,t)_E=(t,N_{E/F}x)_F.
$$

`BlockStar.symbol_multiset` combines the factors into $(t,\det g)_F$. Including the factor $(-1,t)_F$ from the skew determinant and applying symmetry gives the claimed sign.
