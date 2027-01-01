# Toral integrality for logarithmic derivatives in a Borel frame

`Langlands.Ngo.Local.DiscBorelDerivativeStatement` concerns a split pinned
group over a field $k$ with positive Borel $P$, torus $T$ and positive
unipotent subgroup $U$. Let $D\hookrightarrow E$ be an injection of
$k$-algebras with $E$ a field. A $k$-algebra map
$d:E\to E[\varepsilon]/(\varepsilon^2)$ lifting the identity has the
form $d(a)=a+\varepsilon\partial(a)$. Suppose
$\partial(a)/a\in D$ for every $a\in E^\times$.

For $b\in P(E)$ and $u\in G(E)$, let $v,w$ be the left logarithmic
derivatives of $bu,u$, respectively. Lean specifies these vectors by
$d(bu)=(bu)v$ and $d(u)=uw$, with group elements on the right regarded
as constant dual-number points and Lie vectors as identity tangent points.
Then $y=\operatorname{Ad}(u)(v-w)$ lies in the Lie algebra of $P$ over
$E$. Moreover there is $z\in\operatorname{Lie}T(D)$ such that
$y-z_E\in\operatorname{Lie}U(E)$.

The motivation is the fixed flag problem in Ngô, *Le lemme fondamental
pour les algèbres de Lie*, §3.7, pp. 46–47. In a Borel factorization
with $u$ integral and $w$ integral, this identifies the toral contribution
of the other factor without requiring $b$ to be integral. The existence of
the factorization and the hypothesis on scalar derivatives are separate.
