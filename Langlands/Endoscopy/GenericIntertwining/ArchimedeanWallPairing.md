# Initial pairing on opposite wall radicals

This is a geometric criterion for reflected adjointness of the unnormalized integrals of [AGIKMS, Appendix A.6, p. 151](https://arxiv.org/abs/2410.13504v3). It concerns a same-Levi lift $w:P\to Q$ with representative $1$, unitary inducing data $\sigma$ and a split direction $H$ for $P$.

`OppositeChart w H T` supplies a continuous homomorphism $\iota:L\to G$ from a real reductive group with a parabolic pair $T$. The intended $L$ is the larger Levi on the wall. The homomorphism takes the maximal compact into the ambient maximal compact. It maps the radical $N$ of $T$ into the radical of $Q$ and its Cartan image into that of $P$. Every element of the Levi slice of $T$ must map to $m\exp X$ with $m$ in the zero Levi of $Q$ and

$$
w_{\rm split}X\in\mathbb R H,\qquad
\rho_P(w_{\rm split}X)+\rho_Q(X)=0.
$$

`OppositeChart.paired` uses one Haar measure on $N$. It assumes the forward and reverse operators have `RadicalIntegral` formulas along $\iota n$ and $\iota\theta(n)$ respectively, including the uniform bounds for compact arguments. The result is adjointness in any fixed compact pictures at parameters $\nu,\nu'$ satisfying $\nu'(H)=-\overline{\nu(H)}$, with the parameters for $Q$ transported by $w$. Existence of the chart and the measure formulas are separate hypotheses.

For smooth flat sections $F,D$ at these two parameters, normalized covariance and the two displayed conditions make the conjugated exponential factor of $F$ cancel the factor of $D$ on the Levi slice. Both zero-Levi actions are the same unitary action. Consequently the compact average of $\langle F,D\rangle$ pulled back to $L$ is left invariant by the slice. It is continuous and right invariant by the compact subgroup. The two Fubini formulas give its integrals over $N$ and $\theta(N)$, since the unintegrated section in each pairing is invariant by the corresponding radical. `integral_cartan_radical` identifies the integrals. Finally the $L^2$ inner products of the embedded smooth sections agree with the compact integrals, and flat transport is the identity on compact restrictions.
