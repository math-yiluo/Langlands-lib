# Comparing the twisted Casimir orbit sums

`TwistedCasimirBlocksStatement` is the scalar calculation of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, IX.2.4 (2)–(6), pp. 1013–1016. It uses the following coordinates for the orbit sums. The common indexing and the identifications of the dual centres with these coordinates are hypotheses in applying the calculation.

## The index sum

In split codimension one choose a coordinate on the one-dimensional complex torus $\widehat{\mathcal T}$ of p. 1014. Write $a>0$ for the absolute degree of the restricted dual root and $n$ for the orbit length. On translating by one solution of the required norm equation (value $1$ or $-1$ according to type), the parameter set is the group of $(na)$-th roots of unity. For each such $s$ the indivisible restricted root in the endoscopic system has absolute degree $b_s$ with $a=b_sk_s$. These are the fields `degree`, `orbit`, `base`, `k` and `factor` of `CasimirFibre`. The index in the coordinates of p. 1015 is the inverse cardinality of the kernel of the $b_s$-power map. `weight` sums these indices multiplied by $k_s^{-1}$. The first conclusion is that this sum equals $n$.

## Contributions

Write $K(x)=(1-x)^{-1}(1-x^{-1})^{-1}$, $c=-|N\alpha|_{A_{\tilde M}}|$, and $x=N\alpha(\delta)$. A type 1 term has ordinary value $cn_\alpha K(x)$ and transferred value $cb_\alpha K(x)$ where $b_\alpha$ now means the full `weight` as in (6). The identity holds for every $x$ with Lean's total inverse. A type 2 orbit and its associated type 3 orbit have $n_\alpha=2n_\beta$ and $x\ne0,1,-1$. Their ordinary and transferred contributions are

$$cn_\alpha K(x)+cn_\beta K(-x),\qquad 2cb_\alpha K(x^2)+cb_\beta K(x).$$

`TwistedCasimirBlock` packages the two cases and `CasimirExpansion` uses a common finite enumeration of them. The remaining conclusions give equality per block and after summing. The empty enumeration covers the two zero functions in higher codimension. The passage from the root systems and transfer indices to these expansions uses the root classification in MW I.1.6 and the index identifications of IX.2.4. This statement works after those identifications and does not derive the classification.
