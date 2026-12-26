# Restriction of the orders of extremal vectors: proof

The module `Langlands.Endoscopy.Weighted.RootOrdersProof` proves

* `Unramified.rootOrders : RootOrdersStatement`,

the order comparison of Mœglin–Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. 1, II.1.3 (1)–(2), pp. 189–191, in the form stated on the
page of [`RootOrders`](RootOrders.md). The proof follows the outline given
there: one wall at a time, the symmetric cofactors are units near one, a
cocharacter retracts the torus onto the wall, and a strict inequality of orders
would make a nonvanishing vector function vanish arbitrarily close to one.

Notation: $b$ is a point of `Torus F I`, $b^\beta$ is `eval β b`, and
$w_\beta(b)=b^\beta-1$ is `wall β b`. The topology of $F$ is that of the
local field, through the normed field structure `LocalGalois.localNormedField`
used by the continuity lemmas of `TorusCancellationProof`.

## Density off walls

`dense_off`: for $\beta\neq0$ the points with $b^\beta\neq1$ are dense. Near a
point $x$ with $x^\beta=1$, choose a coordinate $i$ with $\beta_i\neq0$ and
multiply $x_i$ by $z\in F^\times$. The character takes the value
$z^{\beta_i}$ there. Since units form an open subset of $F$, such $z\neq1$
exist arbitrarily close to one, and `symmetricPower` with exponent
$|\beta_i|$ gives $z^{|\beta_i|}-z^{-|\beta_i|}\neq0$, so $z^{\beta_i}\neq1$.
`dense_many` intersects finitely many of these dense open sets.

## Points on one wall only

`isolate`: let $\alpha_j$ be primitive, with $\langle\alpha_j,\nu\rangle=1$,
and assume no $\alpha_i$ with $i\neq j$ is an integral multiple of $\alpha_j$.
The retraction $r(b)_l=b_l\,(b^{\alpha_j})^{-\nu_l}$ (`wallRetract`) is
continuous, fixes one and satisfies $r(b)^{\alpha_j}=1$
(`torusEval_wallRetract_self`). For $i\neq j$,
$r(b)^{\alpha_i}=b^{\beta_i}$ with
$\beta_i=\alpha_i-\langle\alpha_i,\nu\rangle\alpha_j\neq0$. Given a property
holding near one, `dense_many` gives $x$ near one with $x^{\beta_i}\neq1$ for
all $i\neq j$ and the property at $r(x)$. The point $a=r(x)$ lies on the wall
of $\alpha_j$, off the walls of all other $\alpha_i$, and has the property.

## Extracting one wall

For $t=b^\beta$, `pow_sub_inv_pow_eq` and $t-t^{-1}=(t-1)(1+t^{-1})$ give
(`split_factor`)
$$t^n-t^{-n}=w_\beta(b)\cdot u_{\beta,n}(b),\qquad
 u_{\beta,n}(b)=(1+b^{-\beta})\,\mathrm{symmetricCofactor}(n,b^\beta).$$
The factor $u_{\beta,n}$ (`unitFactor`) is continuous, and
$u_{\beta,n}(1)=2n\neq0$ for $n>0$ in characteristic zero
(`symmetricCofactor_one`). No condition on the residue characteristic enters.

Fix $j$. `split_order` writes
$$Q_{\alpha\circ q,n,e}(b)=w_{\alpha_j}(b)^{\sum_{q(k)=j}e_k}\,R_j(b),\qquad
 R_j(b)=\prod_k\bigl(\varepsilon_k(b)\,u_{\alpha_{q(k)},n_k}(b)\bigr)^{e_k},$$
where $\varepsilon_k=1$ if $q(k)=j$ and $\varepsilon_k=w_{\alpha_{q(k)}}$
otherwise (`rest`). The case $K=J$, $q=\mathrm{id}$ treats $Q_{\alpha,m,d}$.
$R_j$ is continuous (`continuous_rest`), and near one it is nonzero at every
point off the walls of the $\alpha_i$ with $i\neq j$ (`rest_ne`), since the
factors $u$ are nonzero near one.

## Comparing the orders on one wall

`compare_one`: let $w=w_{\alpha_j}$, let $f,g$ be continuous, let $U$ be
dense, and assume $w^d f=w^e g$ on $U$ near one and $f\neq0$ near one off the
walls of the $\alpha_i$, $i\neq j$. Then $e\le d$. Otherwise $e=d+r+1$.
Cancelling $w^d$ at the points of $U$ with $w\neq0$ gives $f=w^{r+1}g$ there.
These points are dense, being the intersection of $U$ with the dense open set
of `dense_off`, and both sides are continuous, so $f=w^{r+1}g$ on a
neighborhood of one. At a point $a$ given by `isolate` this makes $f(a)=0$,
while $f(a)\neq0$ since $a$ lies off the other walls.

## The two assertions

`root_orders` proves the first assertion. Take $U,v,f,g$ from
`CommonOrbitVector`, and write $Q_{\alpha,m,d}=w^{d_j}A$ and
$Q_{\alpha\circ q,n,e}=w^{e'_j}B$ with $e'_j=\sum_{q(k)=j}e_k$ by
`split_order`. On $U$ near one, $f=Q_{\alpha,m,d}v$ and
$g=Q_{\alpha\circ q,n,e}v$, so
$$w^{d_j}\,(A\,g)=w^{e'_j}\,(B\,f).$$
The functions $Ag$ and $Bf$ are continuous. As $f(1)\neq0$, $g(1)\neq0$ and
by `rest_ne`, both are nonzero near one off the walls of the $\alpha_i$,
$i\neq j$. `compare_one` applied in both directions gives $e'_j\le d_j$ and
$d_j\le e'_j$. The positivity of the powers $m_j,n_k$ is used only for the
nonvanishing of the cofactors at one.

`rootOrders` adds the second assertion. For each weight $\lambda$ of the
family, the hypothesis gives orders $d,e$ with $d_j=\lambda(x_j)$,
$e_k=\lambda(y_k)$ and `CommonOrbitVector`. The first assertion gives
$\lambda\bigl(x_j-\sum_{q(k)=j}y_k\bigr)=d_j-\sum_{q(k)=j}e_k=0$. Since the
family separates points, $x_j=\sum_{q(k)=j}y_k$.
