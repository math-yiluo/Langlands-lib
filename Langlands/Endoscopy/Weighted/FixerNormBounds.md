# Weighted coordinate bounds and scalar extensions of linear maps

The module `Langlands.Endoscopy.Weighted.FixerNormBounds` holds the normed
linear algebra behind the openness and compactness of full facet fixers
(`Langlands.Endoscopy.Weighted.FacetFixerTopologyProof`). It does not mention
groups or charts.

## Setting

Let $F\subseteq K$ be nontrivially normed fields with $K$ a normed
$F$-algebra. Let $V$ be an $F$-vector space with a basis $u_1,\dots,u_n$
(`u : Module.Basis (Fin n) F V`). Let $W$ be a $K$-vector space with a
$K$-linear isomorphism $\kappa:K\otimes_F V\to W$. Let
$\Phi:W\to K^J$ be an injective $K$-linear map to a finite product, and let
$\rho_j>0$ be weights for $j\in J$. For $t\ge 0$ the *weighted bound* of
radius $t$ on $Y\in W$ is
$$
\|\Phi(Y)_j\|\le t\,\rho_j\qquad(j\in J).
$$
An $F$-linear map $A:V\to V$ acts on $W$ through its scalar extension,
$Y\mapsto \kappa\bigl((K\otimes A)(\kappa^{-1}Y)\bigr)$.

## Declarations

- `norm_apply_le`: for a $K$-linear map $L:K^J\to K^I$ and $y$ with
  $\|y_j\|\le s$ for all $j$, $\|L(y)_k\|\le\bigl(\sum_j\|L(e_j)_k\|\bigr)s$.
  The proof expands $y=\sum_j y_j e_j$ and applies the triangle inequality.
- `exists_pos_le`: a positive function on a finite type has a positive lower
  bound, namely $\bigl(\sum_j\rho_j^{-1}+1\bigr)^{-1}$.
- `exists_diff`: for every $q>0$ there is $\varepsilon>0$ with this property.
  If
  $\|\Phi(\kappa(1\otimes(Au_k-u_k)))_j\|\le\varepsilon$ for all $k$ and $j$,
  then for every $t\ge0$ and every $Y$ with the weighted bound of radius $t$,
  $$
  \bigl\|\Phi\bigl(\kappa((K\otimes A)\kappa^{-1}Y)\bigr)_j-\Phi(Y)_j\bigr\|
  \le q\,t\,\rho_j\qquad(j\in J).
  $$
  The constant $\varepsilon$ does not depend on $t$.
- `one_tmul_injective`: $x\mapsto 1\otimes x$, $V\to K\otimes_F V$, is
  injective. Compare coordinates in the basis `u.baseChange K`.
- `exists_bound` (for complete $F$): let $\tau:T\to\mathbb R$ be unbounded
  above. There is $R$ with this property. If the scalar extension of $A$
  preserves the weighted bounds of every radius $\tau(d)$, then every
  coordinate of every $A(u_k)$ in the basis $u$ has norm at most $R$.

## Proofs

**`exists_diff`.** A left inverse $g$ of $\Phi$
(`LinearMap.exists_leftInverse_of_injective`) and the coordinates of the basis
$1\otimes u_k$ of $K\otimes_F V$ give a $K$-linear map
$c:K^J\to K^n$. It sends $\Phi(Y)$ to the coordinates $c_k$ of
$\kappa^{-1}Y$. By `norm_apply_le`, a weighted bound of radius $t$ gives
$\|c_k\|\le L\,t\,\sum_j\rho_j$, where $L$ depends only on $c$. Moreover
$$
(K\otimes A)(\kappa^{-1}Y)-\kappa^{-1}Y=\sum_k c_k\,\bigl(1\otimes(Au_k-u_k)\bigr),
$$
so the difference in coordinate $j$ is
$\sum_k c_k\,\Phi(\kappa(1\otimes(Au_k-u_k)))_j$. Its norm is at most
$n\,L\,t\,(\sum_j\rho_j)\,\varepsilon$. Choose $\delta_0\le\min_j\rho_j$ by
`exists_pos_le` and set
$\varepsilon=q\delta_0/\bigl((n+1)(L+1)(\sum_j\rho_j+1)\bigr)$. Then the
bound is at most $q\,t\,\delta_0\le q\,t\,\rho_j$.

**`exists_bound`.** The $F$-linear map
$f:F^n\to K^J$, $x\mapsto\Phi\bigl(\kappa(1\otimes\sum_k x_ku_k)\bigr)$, is
injective by `one_tmul_injective` and the injectivity of $\kappa$ and
$\Phi$. Since $F$ is complete and $F^n$ is finite-dimensional, $f$ is
antilipschitz (`LinearMap.exists_antilipschitzWith`):
$\|x\|\le C\|f(x)\|$. Fix $k$. The vector $Y_k=\kappa(1\otimes u_k)$ has a
weighted bound of radius
$t_0(k)=\sum_j\|\Phi(Y_k)_j\|/\rho_j$. Choose $d_k$ with
$t_0(k)\le\tau(d_k)$. The image of $Y_k$ under the scalar extension of $A$
is $\kappa(1\otimes Au_k)$. By hypothesis it keeps the bound of radius
$\tau(d_k)$, so $\|f(\text{coordinates of }Au_k)\|\le\tau(d_k)\sum_j\rho_j$.
Hence
$R=C\,\bigl(\sum_k\tau(d_k)\bigr)\sum_j\rho_j$ works, and it does not
depend on $A$.
