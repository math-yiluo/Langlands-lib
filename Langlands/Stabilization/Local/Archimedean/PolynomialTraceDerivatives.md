# Derivatives of the finite sum with central multipliers

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. II,
IX.8.7 (9)–(11), printed pp. 1134–1135 (PDF pp. 574–575), explain the
factor of polynomial growth in (11) by the evaluation of the central
polynomials at the shifted infinitesimal character. `PolynomialTraceDerivativesStatement`
isolates this calculus step on one spectral plane.

Let $E,Y$ be real normed spaces for the torus and spectral variables.
`TraceJetBound m A f p` means that $f$ is $C^m$ at $p$ and the operator
norms of all its real derivatives through order $m$, including the
absolute value at order zero, are at most $A$ there. Consider
$$
 F(x,y)=f(x,y)+\sum_{i<r} b_i(y)g_i(x,y),\qquad
 b_i(y)=P_i(a+Ly)
$$
for complex polynomials in $d$ variables and a continuous real linear map
$L:Y\to\mathbb C^d$. Fix $m$ and the multipliers. There are $C\ge 0$ and
$N\in\mathbb N$ such that a common jet bound $A\ge 0$ for $f,g_i$ at
any $(x,y)$ gives a jet bound $C(1+\|y\|)^N A$ for $F$ there. For
$j\le m$, the $j$-th derivative in $x$ of $F$ is the same sum of the
corresponding derivatives of $f,g_i$, with the original $b_i(y)$.

In (9), $f$ comes from the translated cutoff term and the $g_i$ from
the translated iterates of the Laplacian on the second test. The
statement assumes their bounds at the point. It controls joint
derivatives of **total** order at most $m$. Taking $m$ large enough
allows a prescribed pair of derivative orders in the two variables.
