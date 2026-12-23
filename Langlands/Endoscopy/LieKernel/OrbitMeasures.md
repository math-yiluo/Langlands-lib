# Coherent orbital measures with self-dual Cartan normalization

Let $G$ be connected reductive over a characteristic-zero nonarchimedean local field $F$. Fix a unitary additive character $\psi$ as in [Comparison](Comparison.md) and a symmetric nondegenerate invariant form $B$ on $\mathfrak g(F)$.

`OrbitMeasuresStatement` first asserts that $B$ restricts nondegenerately to each regular semisimple centralizer $\mathfrak t_x$. For **any** fixed Haar measure $dg$ on $G(F)$ it then asserts the existence of a system of torus and quotient measures for the regular orbits. Its defining properties are as follows.

* The quotient measure on $T_x(F)\backslash G(F)$ is compatible with $dg$ and $dt_x$ in the sense of `SimultaneousTransfer.OrbitMeasure`.
* Conjugation carrying $T_x(F)$ to $T_y(F)$ carries $dt_x$ to $dt_y$, even if it does not carry $x$ to $y$.
* The self-dual measure for $(v,w)\mapsto\psi(B(v,w))$ on $\mathfrak t_x$ is additive Haar and [matches](CartanExponential.md) $dt_x$ under the local exponential. Thus the toral factors $b(x)$ in [Analysis](Analysis.md) can all be taken equal to one.

## Derivation

The zero weight space for the centralizer torus is orthogonal to the nonzero weight spaces. This explains nondegeneracy on the Cartan. Conjugation identifies the restricted pairings and their self-dual measures. The uniqueness of the matching torus Haar measure then explains why this choice is coherent.

This specializes the freedom of torus measures in J.-L. Waldspurger, *Le lemme fondamental implique le transfert* (1997), §1.1 pp. 153–154 and §2.5 p. 162, using the exponential convention of *Une formule des traces locale pour les algèbres de Lie p-adiques* (1995), I.6(2) pp. 45–46. No normalization of the ambient group measure by the form is imposed.
