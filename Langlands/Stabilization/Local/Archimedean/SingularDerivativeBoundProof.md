# Proof of the uniform bound from derivative bounds with a singular factor

`Langlands.Stabilization.Local.Archimedean.singularDerivativeBound` proves
`SingularDerivativeBoundStatement` of the module
[`SingularDerivativeBound`](SingularDerivativeBound.md): the Lemma of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
IX.8.1, printed pp. 1111–1112, quoted there from Arthur, *Parabolic transfer
for real groups*, Lemma 6.2 (author's preprint, pp. 89–90). Arthur leaves the
proof to the reader. The Lean proof follows the argument sketched in the
statement's page, with one change: the Taylor formula with integral remainder
is replaced by the mean value inequality applied to the Taylor sum, so no
integral appears.

Throughout, $V=\mathbb R^n$ is `EuclideanSpace ℝ (Fin n)`, $B$ its closed unit
ball, $U=V_{\mathrm{reg}}=\{v:l_i(v)\neq0\ \forall i\}$, $\partial_j$ is
`euclideanPartial j` and $D(\partial)\varphi$ is
`constantCoefficientOperator D φ`. The helper results are in the namespace
`Langlands.Stabilization.Local.Archimedean.SingularDerivativeBoundProof`. The
hypothesis that the forms $l_i$ are nonzero is not used.

## Constant-coefficient operators on an open set

Let $U$ be open and $\varphi$ smooth on $U$.

- `partial_eqOn`, `contDiffOn_partial`: $\partial_j\varphi$ on $U$ depends only
  on $\varphi|_U$ and is again smooth on $U$.
- `partial_comm`: $\partial_i\partial_j\varphi=\partial_j\partial_i\varphi$ on
  $U$. Both sides at $x$ equal the second derivative
  $d^2\varphi(x)(e_i,e_j)$ in the two orders, which agree by
  `ContDiffAt.isSymmSndFDerivAt`.
- `euclideanMonomialOperator m` applies $\partial_0^{m_0},\dots,
  \partial_{n-1}^{m_{n-1}}$ along the list `List.finRange n`. For a general
  list $L$ the same composite is `foldPartial L m`. By induction on $L$, using
  `partial_iterate_comm` to move $\partial_i$ past the powers of the other
  partials, `partial_foldPartial` shows that for $i$ occurring once in $L$,
  $\partial_i\,\mathrm{foldPartial}_L^m\varphi=
  \mathrm{foldPartial}_L^{m+e_i}\varphi$ on $U$. For $L$ = `List.finRange n`
  this is `partial_monomial`: $\partial_i\partial^m\varphi=\partial^{m+e_i}\varphi$
  on $U$.
- `evalOp φ x` is the $\mathbb C$-linear functional $D\mapsto D(\partial)\varphi(x)$
  on `MvPolynomial (Fin n) ℂ` (a `Finsupp.linearCombination` of the values
  $\partial^m\varphi(x)$ composed with the coefficient map); `evalOp_apply`
  identifies it with `constantCoefficientOperator`.
- `dirPoly u` is the linear map $P\mapsto\sum_iu_i\,PX_i$, the multiplication by
  the symbol of the directional derivative $\partial_u$.
  `fderiv_constantCoefficientOperator`: for $x\in U$,
  $d(D(\partial)\varphi)(x)\,u=(\mathrm{dirPoly}_u D)(\partial)\varphi(x)$. This
  follows from $u=\sum_iu_ie_i$, `partial_monomial` and `evalOp_mul_X`, which
  computes $(PX_i)(\partial)\varphi(x)=\sum_mP_m\,\partial^{m+e_i}\varphi(x)$
  from `MvPolynomial.support_mul_X` and `MvPolynomial.coeff_mul_X`.
- `norm_dirPoly_pow_le`: for every $\mathbb C$-linear functional $\Lambda$ and
  every $u$ with $|u_i|\le2$,
  $$\|\Lambda((\mathrm{dirPoly}_u)^jP)\|\le2^j\sum_{\sigma:\{0,\dots,j-1\}\to\{0,\dots,n-1\}}
  \Big\|\Lambda\Big(P\prod_tX_{\sigma(t)}\Big)\Big\| ,$$
  by induction on $j$, splitting a word of length $j+1$ into its first letter
  and the rest (`Fin.consEquiv`).

## The Taylor sum

`hasDerivAt_taylorSum`: if $f_j'(t)=f_{j+1}(t)$ for all $j$, then
$$G_M(s)=\sum_{j=0}^{M}\frac{(1-s)^j}{j!}f_j(s)\quad\text{has derivative}\quad
G_M'(t)=\frac{(1-t)^M}{M!}f_{M+1}(t),$$
by induction on $M$: the derivative of the new term
$\frac{(1-s)^{M+1}}{(M+1)!}f_{M+1}(s)$ cancels the previous derivative except
for $\frac{(1-t)^{M+1}}{(M+1)!}f_{M+2}(t)$.

## The estimate along a segment

`segment_sign`: if $a,b\neq0$ have the same sign and $0\le t\le1$, then
$(1-t)a+tb\neq0$ and $|(1-t)a+tb|\ge(1-t)|a|$. `isOpen_regular`: $U$ is open.

`segment_estimate`. Let $v,w\in B\cap U$ with $l_i(w)>0\iff l_i(v)>0$ for all
$i$, and $K>0$ with $2^{kq+1}B_w\le K$, where
$B_w=(\prod_i|l_i(w)|)^{-q}$. Put $M=kq$, $u=v-w$, $\gamma(t)=w+tu$ and
$$S_j=\sum_{\sigma:\{0,\dots,j-1\}\to\{0,\dots,n-1\}}c\Big(K\,D\prod_tX_{\sigma(t)}\Big).$$
The claim is $|D\varphi(v)|\le\sum_{j=0}^{M+1}S_j$. The proof:

1. $l_i(\gamma(t))=(1-t)l_i(w)+tl_i(v)$, so for $0\le t\le1$ the point
   $\gamma(t)$ lies in $U$ (`segment_sign`) and in $B$ (convexity of the
   ball), and $\prod_i|l_i(\gamma(t))|\ge(1-t)^k\prod_i|l_i(w)|$. Hence for
   $0\le t<1$,
   $(\prod_i|l_i(\gamma(t))|)^{-q}\le(1-t)^{-M}B_w$.
2. The hypothesis applied to $KQ$ instead of $Q$ gives
   $|Q(\partial)\varphi(x)|\le K^{-1}c(KQ)\prod_i|l_i(x)|^{-q}$ for
   $x\in B\cap U$.
3. $|u_i|\le\|u\|\le\|v\|+\|w\|\le2$. Let
   $f_j(t)=((\mathrm{dirPoly}_u)^jD)(\partial)\varphi(\gamma(t))$. By
   `fderiv_constantCoefficientOperator` and the chain rule, $f_j'=f_{j+1}$ on
   $[0,1]$. By `norm_dirPoly_pow_le`, step 2 and step 1, with
   $\rho=K^{-1}B_w$,
   $$|f_j(t)|\le2^j\rho\,(1-t)^{-M}S_j\qquad(0\le t<1).$$
4. For the Taylor sum $G=G_M$ of `hasDerivAt_taylorSum`, and $0\le t<1$,
   $$|G'(t)|=\frac{(1-t)^M}{M!}|f_{M+1}(t)|\le\frac{2^{M+1}\rho}{M!}S_{M+1}\le S_{M+1},$$
   since $2^{M+1}\rho\le1$. The singular factor $(1-t)^{-M}$ cancels exactly.
   The mean value inequality `norm_image_sub_le_of_norm_deriv_le_segment_01'`,
   which only needs the bound on $[0,1)$, gives $|G(1)-G(0)|\le S_{M+1}$.
5. $G(1)=f_0(1)=D\varphi(v)$, and
   $|G(0)|\le\sum_{j\le M}\frac{2^j\rho}{j!}S_j\le\sum_{j\le M}S_j$. Therefore
   $|D\varphi(v)|\le|G(0)|+|G(1)-G(0)|\le\sum_{j=0}^{M+1}S_j$.

## The choice of the list

In `singularDerivativeBound`, the sign pattern of $v$ is
$p(v)=(l_i(v)>0)_i\in\{\mathrm{true},\mathrm{false}\}^k$. For each of the
finitely many patterns $p$ realized by a point of $B\cap U$, choose such a point
$w_p$; for the other patterns put $w_p=0$. Let
$B(x)=(\prod_i|l_i(x)|)^{-q}$ (a nonnegative number, with Lean's
convention $0^{-1}=0$) and
$$K=2^{kq+1}\Big(1+\sum_pB(w_p)\Big)>0 .$$
The list $D_1,\dots,D_m$ consists of the polynomials
$K\,D\prod_tX_{\sigma(t)}$ for all $j\le kq+1$ and all
$\sigma:\{0,\dots,j-1\}\to\{0,\dots,n-1\}$, enumerated by
`Finset.univ.toList` of the sigma type; it depends only on $n$, the $l_i$, $q$
and $D$. The sum of $c$ over it is $\sum_{j=0}^{kq+1}S_j$
(`Finset.sum_map_toList`, `Fintype.sum_sigma`, `Finset.sum_range`).

Given $c$, $\varphi$ and $v\in B\cap U$, the point $w=w_{p(v)}$ lies in
$B\cap U$ with the same signs as $v$, and $B(w)\le\sum_pB(w_p)$ because all
terms are nonnegative, so $2^{kq+1}B(w)\le K$. Now `segment_estimate` gives the
conclusion. The constants of the source's argument are absorbed into $K$, as
in the statement's page: $c$ is evaluated at $K\,D\prod_tX_{\sigma(t)}$ instead
of being multiplied by a constant.
