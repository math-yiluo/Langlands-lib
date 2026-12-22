# From invariant jets to a common translate

Let a finite group $G$ act by $k$-algebra endomorphisms $\rho$ of a
commutative algebra $A$. Take two $k$-points with values in a commutative
$k$-algebra $R$, written as homomorphisms $f,g:A\to R$. For an additive
valuation $v:R\to\mathbb R\cup\{\infty\}$, `InvariantJet` at depth $D$
means $v(f(a)-g(a))\ge D$ for all $G$-invariants $a$.

Suppose $v$ is nonnegative on $R$ and $v(|G|)=0$. For $m=|G|$,
`InvariantJet.exists_translate` takes $D=m^2 d$ and produces a single
$w\in G$ with $v(g(a)-f(\rho(w)a))\ge d$ for **all** $a\in A$.
This estimate is derived to lift congruences on a finite quotient, in
particular a quotient of a Cartan space by a Weyl group. The bound has
no dependence on the size of a residue field.

The proof first allows coefficients in $R$. Write $f_t$ for `translate`,
the $R$-algebra map on $R\otimes_k A$ sending $x\otimes a$ to
$x f(\rho(t)a)$, and similarly for $g_t$. For every $p$ the difference
$\sum_t f_t(p)-\sum_t g_t(p)$ has valuation at least $D$. Indeed on a
simple tensor we can test the invariant $\sum_t\rho(t)a$ and multiply by
$x$. The ultrametric inequality gives the sum step in tensor induction.

Otherwise choose one witness $a_w$ per $w$ for the failure of the desired
bound. Put $b_w=f(\rho(w)a_w)$ and $c=\prod_w(g(a_w)-b_w)$, so that
$v(c)<md$. Form
$$
 q_u=\prod_w(1\otimes\rho(u)a_w-b_w),\qquad p=\prod_u(c-q_u).
$$
For every $t$, each $f_t(q_u)$ vanishes by its factor at $w=tu$.
In contrast $g_t(q_{t^{-1}})=c$. Thus $f_t(p)=c^m$ and $g_t(p)=0$.
The difference of orbit sums is $m c^m$, of valuation strictly below
$m^2d$. This contradicts the tensor estimate.
