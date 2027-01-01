# Centralizing vectors in a span of flag directions

`Langlands.Ngo.Local.DiscFlagCentralLiftStatement` reduces the toral lift
condition of `DiscFlagDirectionsStatement` to a condition on the generators.
It is an internal algebraic step motivated by the fixed flag dimension
problem in Ngô, *Le lemme fondamental pour les algèbres de Lie*, §3.7,
pp. 46–47.

Let $R\to D\hookrightarrow E$ be maps of commutative algebras over a field
$k$, with $E$ a field. Fix a split pinned group over $k$ in good
characteristic and finite Lie coordinates $C$. Suppose $Y$ over $R$ has
$Y_E=\operatorname{Ad}(g)\xi$ with $\xi$ toral and its root discriminant
invertible. Fix a positive Borel element $q$ over $E$ and $r\in E^\times$.
For each generator $v\in T\subseteq R^n$, suppose
$$
v_E=rC(x),\qquad \operatorname{Ad}(qg^{-1})x-w_E\in\mathfrak u(E)
$$
for some Lie vectors $x$ over $E$ and $w$ over $D$, where $\mathfrak u$
is the positive unipotent Lie algebra. Then every $v$ in the $R$-span of
$T$ killed by the adjoint differential at $Y$ satisfies
$v_E=rC(\operatorname{Ad}(g)z_E)$ for a toral vector $z$ over $D$.

The common frame and the factorization of $R\to E$ through $D$ allow
addition and scalar multiplication of witnesses. The single-vector
criterion `DiscCentralDirectionsStatement` then applies in the toral
frame. No centralizer condition on the generators themselves is needed.
