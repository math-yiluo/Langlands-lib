# The two real correction products modulo weak equivalence

`LogGerms.RealComparisonGermStatement` combines the comparison of correction factors in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1 (2016), II.1.3 (1) p. 189, II.1.4 (1) p. 192 and II.1.5 pp. 194–196 with the logarithmic germs of V.6.1–2 pp. 564–567. It concerns the coefficients used in (4)–(5) of V.6.2 at root scale $B=1$. It makes no assertion about equality of orbital integrals.

Take a finite root set $R$ in a finite-dimensional real inner product space and Levi split spaces $L\le a$. Use `RealCorrection` for a real point in the Levi chart at $L$. Each rank-one test coroot must lie on its root line. Assume `IndivisibleSystem` for the geometric roots, the real roots and the nonzero restrictions of $R$ to $L$, each with its own indivisible roots. Use the spectral convention $i\Lambda/2$ of `correctionFamily`.

For $H$ in `regular R a`, put $x=\operatorname{pr}_L H$. Write $u(H)$ for the spectral zero value of the modified family at $x$. For a Levi split space $K\le L$, let $A_K(H)$ be Arthur's original Levi correction from $L$ to $K$ at $x$. In `residualSum` write $D_K(x)$ for the sum over parabolics $Q$ with split space $K$ of the comparison primes at spectral zero. Their coefficient vector is the modified vector minus Arthur's. For $n\alpha$ with $\alpha$ indivisible and $n>0$, their base is
\[
 \sum_{j=0}^{n-1} e^{j\alpha(x)} e^{-(n-1-j)\alpha(x)}.
\]
This is the quotient of the root base by the indivisible root base off the walls and equals $n$ at zero. The latter value retains the effect of nonreduced roots.

The statement gives the exact formula and the representative obtained by evaluating the smooth factors at zero,
\[
 u(H)=\sum_{K\le L} A_K(H)D_K(x),\qquad
 v(H)=\sum_{K\le L} A_K(H)D_K(0).
\]
Both $u$ and $v$ belong to `logFunctions R a`. They are weakly equivalent, and so are $mu$ and $mv$ for every $m$ in that algebra. For each difference there is a single $r>0$ giving an $O(\|H\|^r)$ bound as $H$ tends to zero in each adequate cone, with constants allowed to depend on the cone. The exact formula comes from the product formula for families and the cancellation on multiples in II.1.5. The passage to germs uses smoothness of the residual primes and stability of weak vanishing under logarithmic multiplication.
