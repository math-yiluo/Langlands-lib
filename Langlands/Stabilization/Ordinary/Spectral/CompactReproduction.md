# Finite weights reproducing centrally projected coefficients

The test spaces in Arthur, *A stable trace formula I*, §3, pp. 38–39, motivate retaining compact types when lifting a test for the character comparison of §6, pp. 88–89, (6.6). This module proves two auxiliary results on averages.

## A single reproducing weight

Let $K$ be a compact topological group with a finite Borel measure $dk$ positive on nonempty open sets. Suppose that the continuous functions with finite-dimensional left translation span are uniformly dense in $C(K,\mathbb C)$. For a finite-dimensional subspace $W$ of all complex functions on $K$, `reproduce` gives one such weight $a$ satisfying
$$
\int_K a(k)u(k)\,dk=u(1)
$$
for every continuous $u$ in $W$.

Indeed the continuous functions belonging to $W$ form a finite-dimensional space $V$ by injection into $W$. The linear `pairing` sends a finite weight to a functional on $V$ by integration of the product. Its range has zero annihilator in $V$ by `exists_mem_finiteWeights_integral_ne_zero`. Finite-dimensional duality gives surjectivity in `onto`. Apply this to evaluation at the identity. There is no conjugation in the pairing.

## Compatibility with projection

Let $Z$ be a closed subgroup of $H$ with a measure $dz$ finite on compact sets, and $\chi$ a continuous circle character. Under the topological hypotheses of `reproduce_projection`, take $f\in C_c(H,\mathbb C)$ and a continuous $t:K\to H$. If $k\mapsto P_\chi f(t(k))$ belongs to $W$, where $P_\chi f(y)=\int_Z f(zy)\chi(z)\,dz$, then
$$
\int_Z\left(\int_K a(k)f(zt(k))\,dk\right)\chi(z)\,dz
=P_\chi f(t(1)).
$$
For `commute`, the integrand is continuous and supported in the product of $Z\cap(\operatorname{tsupp}f)\,t(K)^{-1}$ with $K$, a compact set. Interchange the integrals, then apply reproduction to the continuous projected coefficient. The same weight works for all such $f$ and $t$. This is an averaging result conditional on the coefficient bound and the existence of a lift.
