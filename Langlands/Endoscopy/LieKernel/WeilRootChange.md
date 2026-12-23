# Change of the Weil index on symmetric root orbits

`WeilRootChangeStatement` concerns a connected reductive group $G$ over a characteristic-zero nonarchimedean local field $F$. The two sets of Fourier data in $P,Q$ give nondegenerate invariant symmetric forms $B,B'$ and characters $\psi,\psi'$. The only hypothesis relating them is that the given linear equivalence $\tau$ satisfies
$$
\psi'(B'(v,w))=\psi(B(v,\tau w)).
$$
No analytic property of the kernel functions is needed. For regular semisimple $x$ the assertion supplies a [regular chart](../LieTrace/OrdinaryGeometry.md) and applies to every such chart. The chart identifies $x$ with $t$ in the Lie algebra of its centralizer torus $T$. The assertion supplies $t'$ on the same torus representing $\tau x$.

Write $a_\alpha=d\alpha(t)$ and $a'_\alpha=d\alpha(t')$ for the derivatives of the roots over the algebraic closure $K$. These derivatives are evaluated in the dual numbers after base change. Both families are asserted to give `a`-data, with nonzero values on every root. Values of their extensions away from the roots do not enter the product.

Let $\gamma_P,\gamma_Q$ denote the [Weil indices](Weil.md) for the two half quadratic forms on the full Lie algebra. Let $\gamma_{P,T},\gamma_{Q,T}$ be the indices for the restrictions to the Lie centralizer of $x$. The statement gives absolute value one for both restricted indices and asserts
$$
\gamma_Q\gamma_{P,T} = \gamma_P\gamma_{Q,T}
\prod_{[\alpha]\ \mathrm{symmetric}}
 \operatorname{sgn}_{F_\alpha/F_{\pm\alpha}}(a'_\alpha/a_\alpha).
$$
The product uses `Quotient.out` for each Galois orbit of roots containing its negative. The fields are fixed by the stabilizers of $\alpha$ and $\{\alpha,-\alpha\}$, respectively. The sign is $+1$ on norms and $-1$ otherwise, expressed by [`IsRootNorm`](../TransferFactor/Toral.md). The ratio belongs to the smaller field because both families change sign under negation.

This single-group computation is extracted from J.-L. Waldspurger, *Le lemme fondamental implique le transfert* (1997), §§3.1–3.2, pp. 162–165, especially pp. 164–165, with the phase of §1.1, p. 154. Opposite asymmetric orbits form hyperbolic summands. A symmetric orbit gives a quadratic norm form with a trace to $F$, which explains the norm sign. Keeping the Cartan factor explicit allows use before comparing two groups.
