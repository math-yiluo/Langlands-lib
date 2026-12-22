# Radical integrals under the Cartan involution

This module supplies the measure comparison for the change of variables between opposite radicals in the integral operators of [AGIKMS, Appendix A.6, p. 151](https://arxiv.org/abs/2410.13504v3). The argument works inside a real reductive group $G$ with Cartan involution $\theta$, maximal compact subgroup $K$ and parabolic pair $P$ with Levi $M$ and radical $N$. In the application to adjacent parabolics, $G$ here is the larger Levi on the wall.

Write $G^0$ for `R.zeroGroup` and $H=M\cap G^0$ for `P.leviSlice`. For continuous $\Phi:G\to\mathbb C$ left invariant under $H$ and right invariant under $K$, `integral_cartan_radical` proves

$$
\int_N\Phi(\theta n)\,d\mu(n)=\int_N\Phi(n)\,d\mu(n)
$$

for every Haar measure $\mu$ on $N$. This uses the pushforward of $\mu$ for the opposite radical. It leaves the identification of that pushforward with any separately prescribed measure open. The equality uses Lean's total Bochner integral and does not establish absolute convergence.

* `rightInvariant_slice` proves unimodularity of $H$. Polar decomposition inside $M$ writes an element of $H$ as $ka$ with $k\in K\cap H$ and $\theta(a)=a^{-1}$. Right translation by $k$ preserves Haar by compactness. The modular character is invariant under $\theta$ restricted to $H$, so its positive value on $a$ equals its own inverse.
* `radicalCompact` sends $(n,k)$ to $nk$ in $G^0$. `leviChart_radicalCompact` applies the Haar factorization `ParabolicPair.exists_pos_eq_smul_map_inducingSliceCompactMul` after permuting the product coordinates. This proves the chart property for $\mu$ times probability Haar on $K$ and arbitrary Haar on $H$.
* `LeviChart.integral_eq` applies because $\theta$ stabilizes $G^0$ and $H$. Right invariance of $\Phi$ and the identity $\theta k=k$ remove the compact factor on both sides by projection to $N$.
