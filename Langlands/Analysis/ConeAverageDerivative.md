# Differentiating a family of cone averages

Let $K$ be compact in a finite-dimensional real normed space $V$, with a Borel measure finite on compact sets. For a test density $\varphi$ and a function $f$ define
$$
\operatorname{avg}(\varphi,f,t)=\int_K \varphi(y) f(t^2 y)\,d\mu(y).
$$
The square in the scaling parameter supplies a factor of $t$ in each first derivative. This makes the loss of powers argument in `ConeAverageControl` applicable.

`hasDerivAt_avg` assumes $f$ smooth on an open set containing $t^2K$ and $\varphi$ continuous. The tube lemma gives an interval about $t^2$ on which the dilates of $K$ stay in that open set. Differentiating first in the linear parameter $r$ in $r y$ under the integral, then substituting $r=t^2$, gives
$$
2t\int_K \varphi(y) Df(t^2y)y\,d\mu(y).
$$
For $f=D_w F$, decomposition of $y$ in a basis $e_j$ turns this into $2t$ times the sum of averages of $D_{e_j::w} F$ against $e_j^*(y)\varphi(y)$. The coordinate multipliers preserve smoothness and keep the support in $K$.

For a family of functions smooth on possibly different open sets containing every $t^2K$ for $0\le t\le1$, `controlled_vertex` assumes a common exponent for the power bounds on all words and all smooth densities supported in $K$. Induction reduces the exponent to zero using `PowerBound.step`. At zero each average is continuous by the differentiation formula. A density of integral one then recovers exactly the desired word derivative at the vertex.
