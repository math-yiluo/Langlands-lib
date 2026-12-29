# Lie algebra theta functions on the norm-one quotient

Waldspurger, *Le lemme fondamental implique le transfert* (1997),
§10.8, p. 220 and §10.9, p. 223, integrates sums over the rational Lie
algebra on the left quotient $G(k)\backslash G(\mathbb A_k)^1$.
`LieThetaDescentStatement` records the well-definedness and continuity
of these integrands.

Let $G$ be an affine group scheme locally of finite type over a number
field $k$ with finite Lie coordinates and let $f$ be Schwartz–Bruhat
in those coordinates. For any representative $g$ of $z$ in the norm-one
group the formulas are
$$
\begin{aligned}
\texttt{lieTheta}(f,z)&=\sum_{X\in\mathfrak g(k)} f(\operatorname{Ad}(g^{-1})X),\\
\texttt{lieThetaAbs}(f,z)&=\sum_{X\in\mathfrak g(k)} |f(\operatorname{Ad}(g^{-1})X)|.
\end{aligned}
$$
The definitions use a chosen representative. The statement asserts
convergence to these values for every representative and continuity
of both functions on the quotient. Absolute convergence at each class
and continuity require no elliptic support hypothesis. Integrability on
the whole quotient is a separate issue.
