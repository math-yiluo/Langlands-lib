# Intersections of parameter supports

Let $A$ be a test space equipped with `ClopenTests` over a zero-dimensional Hausdorff space $T$. For $U\subseteq T$ write $D(U)$ for `supportedOn A P.index U`, the algebraic sum of the local duals at the parameters in $U$. Write $P(U)$ for `P.supported U`, defined by annihilation of test functions vanishing over $U$.

`GermSupportCutStatement` gives three facts.

1. $D(U)\cap D(V)=D(U\cap V)$ for arbitrary $U,V$.
2. Each $\delta\in D(U)$ belongs to $P(S)$ for some finite $S\subseteq U$. For any other finite $B\subseteq T$ there is a clopen $W$ containing $S$ with $B\cap W\subseteq S$. The transpose of multiplication by its indicator fixes $\delta$.
3. For every clopen $W$, that transpose sends $P(U)$ into $P(U\cap W)$.

This is an auxiliary result for the proximity convention of Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, II.2.1–2, pp. 260–261, and the support control in II.2.6 (5), p. 269. In parameter coordinates one must impose a neighbourhood condition and a restriction to allowed semisimple values at the same time. The finite-support identity `ClopenTests.supported_eq_sum` and separation by clopens suffice. The statement makes no identification of $P(U)$ with $D(U)$ for arbitrary infinite $U$.
