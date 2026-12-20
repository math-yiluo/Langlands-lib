# Geometric lifts of a tuple of conjugacy classes

`Langlands.Stabilization.Geometric.Descent.GeometricLiftStatement` states
the geometric part of the uniqueness assertion in J. Arthur, *A stable
trace formula II. Global descent*, §1, pp. 13–15, before (1.7) and in
Theorem 1.1(b), (1.9). The registered copy is
`arthur-stable-trace-formula-II`, SHA-256
`1d5eab1934e698ac25225d1d2f8cc7d72cc7df258c73861b4bd8d04fbc2b5e50`.

## Coefficient extension

Let $H$ be a group scheme locally of finite type over a field $k$. Take an
algebraically closed field $K$ over $k$, a nonzero commutative $k$-algebra
$B$ and a $k$-algebra map $K\to B$. The first assertion is that the map
from conjugacy classes of $H(K)$ to those of $H(B)$ is injective.

This formulation comes from the morphism
$(g,x)\mapsto (gxg^{-1},x)$ on $H\times_k H$. If a $K$-point of the
target has a lift after passing to $B$, the fibre over that point is
nonempty because $\operatorname{Spec} B$ is nonempty. The morphism is
locally of finite type, so the rational lifting result
`Langlands.GroupScheme.exists_rationalPoint_lift_of_mem_range` applies.
The statement includes arbitrary classes to avoid any choice of rational
representative or maximal torus in this argument.

## Local tuple

Take a number field $F$, a group scheme $G$ locally of finite type over
$F$, a nonempty finite set $S$ of places and a choice `e` of embeddings
$\overline F\to\overline{F_v}$ for every place. The algebra `localClosure`
uses the actual archimedean or finite completion according to $v$.
`localizeGeometric` applies `closureMap` place by place to the geometric
class from `Langlands.Stabilization.Elliptic.AdelicFibre`. For every tuple
$d=(d_v)_{v\in S}$ of conjugacy classes in $G(\overline{F_v})$, the
second assertion is that
$$
  \{z\in G(\overline F)/\mathrm{conj}\mid z_v=d_v\text{ for all }v\in S\}
$$
has at most one element. Any one place suffices for the injectivity
argument. There is no assertion of existence.

In (1.9) the group has simply connected derived group and $Z=1$.
For semisimple representatives with connected centralizer, a geometric
conjugator between rational representatives has Galois differences in
the connected centralizer, as required for stable conjugacy. Thus the
geometric uniqueness statement can be restricted to the classes with a
rational semisimple representative in that case. The Lean statement leaves
the connectedness and stable conjugacy comparison separate. In particular,
it does not identify stable classes with geometric classes for arbitrary
disconnected centralizers, or bound the number of rational conjugacy
classes in (1.8).
