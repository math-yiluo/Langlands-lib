# Real correction factors as logarithmic functions

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1 (2016), V.6.1, pp. 564–565 and V.6.2, p. 567, use
$r_{\tilde L}^{\tilde L'}(\gamma,\exp(H_L),B)$ in the recursion (4).
`RealCorrectionGermStatement` computes the entries for the ordinary
root scale $B=1$, starting with the rank-one calculations in
`RealCorrection`. It also gives the corresponding entries for the
original prescription and for the comparison family.

Let $K\le L\le a$ be the split spaces of $\tilde L'$, $\tilde L$
and the initial Levi. The input at $L$ includes a point, its Jordan
factors and the rank-one tests over the complex numbers. The coroot
of each test must be a multiple of the corresponding root in the
Euclidean model. The original calculation uses indivisible roots and
adds pole vectors over positive multiples after projection, as in
II.1.2–1.3, pp. 186–189. The modified one subtracts all higher multiples
before projection, as in II.1.4, pp. 191–192. Both project again to the
twisted split space and use its isometry with $L$.

Write $\rho$ for the resulting modified vector system, the original one,
or their difference in that order. The comparison uses the difference
in the exponent of the chamber product, as in II.1.5, pp. 194–196.
`poleScalar` recovers $q_\alpha=\langle\alpha,\rho(\alpha)\rangle/
\langle\alpha,\alpha\rangle$ for $\alpha\ne 0$, with value zero at zero.
`RealPoleExpansion` asserts $\rho(\alpha)=q_\alpha\alpha$ and computes
the chamber value at spectral zero in the chart $H_L=\operatorname{pr}_L H$.
For $T$ the distinct nonzero restrictions to $L$ of the roots vanishing
on $K$ and $n=\dim L-\dim K$, the formula is
\[
 \sum_{U\subseteq T,\ |U|=n}
 \sqrt{\det(\langle\alpha,\beta\rangle)_{\alpha,\beta\in U}}
 \prod_{\alpha\in U}\frac{q_\alpha}{2}
 \log\left|e^{\alpha(H_L)}-e^{-\alpha(H_L)}\right|_{\mathbb R}.
\]
This is `projectedRootSum` with unit scales. It counts both signs and
retains the spectral half in the convention of
`Weighted.Expansions.RootExpansionStatement` for II.3.2, pp. 281–282.
For $K=L$ the value is one. Projection sends the regular domain into
`regularHeights`, and all three functions belong to `logFunctions`.
This calculation concerns the coefficient at the given point. Equality
for different representatives of an induced orbit in V.6.2(3) is a
separate assertion.
