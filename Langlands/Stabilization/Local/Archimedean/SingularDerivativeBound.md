# Uniform bounds from derivative bounds with a singular factor

The module `Langlands.Stabilization.Local.Archimedean.SingularDerivativeBound`
states an elementary lemma of real analysis that Mœglin and Waldspurger use
several times in the local definition of the maps $\epsilon_{\widetilde M}$
over $\mathbb R$: if all constant-coefficient derivatives of a smooth function
on the complement of finitely many hyperplanes are bounded by a constant
times one fixed negative power of the product of the defining linear forms,
then they are in fact bounded.

## Sources

- C. Mœglin, J.-L. Waldspurger, *Stabilisation de la formule des traces
  tordue*, vol. 2, Progress in Mathematics 317 (2016), IX.8.1, "Un lemme
  élémentaire", printed pp. 1111–1112 (PDF pp. 551–552). The Lemma there is
  quoted as Lemma 6.2 of [22].
- J. Arthur, *Parabolic transfer for real groups*, J. Amer. Math. Soc. 21
  (2008), 171–234, Lemma 6.2 (author's preprint, pp. 89–90). Arthur states the
  conclusion as $|D\varphi(\xi)|\le c_0\sum_\alpha c_{D_\alpha}$ with a
  constant $c_0$ independent of $D$ and $\varphi$, attributes the technique to
  Harish-Chandra, and leaves the elementary proof to the reader.

## Definitions

Write $V=\mathbb R^n$ as `EuclideanSpace ℝ (Fin n)`, so that the closed unit
ball `Metric.closedBall 0 1` is the Euclidean ball $B$ of the source.

- `euclideanPartial j φ` is the partial derivative
  $\partial\varphi/\partial x_j$, that is, the Fréchet derivative of
  $\varphi$ applied to the $j$-th standard basis vector.
- `euclideanMonomialOperator m φ` is
  $\prod_j(\partial/\partial x_j)^{m_j}\varphi$ for an exponent vector
  $m$, applied in the order $j=n-1,\dots,0$ from the inside.
- `constantCoefficientOperator D φ` is
  $D(\partial/\partial x_1,\dots,\partial/\partial x_n)\varphi
  =\sum_m D_m\prod_j(\partial/\partial x_j)^{m_j}\varphi$
  for a complex polynomial $D=\sum_mD_mx^m$ in `MvPolynomial (Fin n) ℂ`.
  Every constant-coefficient differential operator on $V$, that is, every
  element of MW's $\mathrm{Diff}_{\mathrm{cst}}(V)$, is of this form.

## Statement

`SingularDerivativeBoundStatement`: let $l_1,\dots,l_k$ be nonzero linear
forms on $V$ (`Module.Dual ℝ (EuclideanSpace ℝ (Fin n))`) and
$V_{\mathrm{reg}}=\{v: l_i(v)\ne0\text{ for all }i\}$. For every $q\in\mathbb N$
and every polynomial $D$ there is a finite list $D_1,\dots,D_m$ of
polynomials such that the following holds. Let
$c:\mathrm{Diff}_{\mathrm{cst}}(V)\to\mathbb R_{\ge0}$ be any function and
$\varphi:V\to\mathbb C$ any function that is $C^\infty$ on $V_{\mathrm{reg}}$.
If
$$
|D'\varphi(v)|\le c(D')\prod_{i=1}^k|l_i(v)|^{-q}
$$
for every $D'$ and every $v\in B\cap V_{\mathrm{reg}}$, then
$$
|D\varphi(v)|\le c(D_1)+\dots+c(D_m)
$$
for every $v\in B\cap V_{\mathrm{reg}}$.

The list $D_1,\dots,D_m$ is chosen before $c$ and $\varphi$; it depends only
on $n$, the forms $l_i$, $q$ and $D$.

## Why it holds

The connected components of $V_{\mathrm{reg}}$ are finitely many open convex
cones $C$, cut out by sign conditions on the $l_i$. In each, fix a point
$w_C$ with $\|w_C\|\le1/2$, and let $\delta>0$ be the least of the numbers
$|l_i(w_C)|$. For $v\in B\cap C$ the segment $\gamma(s)=v+s(w_C-v)$,
$0\le s\le1$, lies in $B\cap C$, and
$|l_i(\gamma(s))|=(1-s)|l_i(v)|+s|l_i(w_C)|\ge s\delta$ because $l_i(v)$ and
$l_i(w_C)$ have the same sign. Put $N=kq+1$ and expand
$f(s)=D\varphi(\gamma(s))$ by Taylor's formula at $s=1$:
$$
f(0)=\sum_{j<N}\frac{(-1)^j}{j!}f^{(j)}(1)
+\frac{(-1)^N}{(N-1)!}\int_0^1 s^{N-1}f^{(N)}(s)\,ds .
$$
Each $f^{(j)}(s)$ is $(\partial_{w_C-v})^jD\varphi(\gamma(s))$, a combination
of the derivatives $\partial^\alpha D\varphi(\gamma(s))$, $|\alpha|=j$, with
coefficients bounded since $\|w_C-v\|\le2$. The hypothesis bounds the terms at
$s=1$ by constants times $c(\partial^\alpha D)$, and the integrand by a
constant times $c(\partial^\alpha D)\,s^{N-1}(s\delta)^{-kq}$, which is
integrable. This is Arthur's form of the bound, with a constant factor.

The constants disappear because $c$ is arbitrary on all of
$\mathrm{Diff}_{\mathrm{cst}}(V)$: the hypothesis for $\lambda D'$ with
$\lambda>0$ reads $|D'\varphi(v)|\le\lambda^{-1}c(\lambda D')\prod|l_i(v)|^{-q}$.
So wherever the argument above bounds a term by $K\,c(D')$, with $K>0$
depending only on $n$, the $l_i$, $q$, $D$ and the points $w_C$, applying the
hypothesis to $KD'$ instead bounds the same term by $c(KD')$. Taking for the
list all operators $K\,\partial^\alpha D$ with $|\alpha|\le N$, with these
constants $K$, for all cones $C$ gives the statement; the terms coming from
other cones only enlarge the sum, since $c\ge0$.

## Choices

- Constant-coefficient operators are encoded by complex polynomials in the
  partial derivatives. This is the algebra $\mathrm{Sym}(V)\otimes\mathbb C$
  of the source written in the standard basis. Two polynomials define the same
  operator on smooth functions exactly when they are equal, so
  $c:\mathrm{Diff}_{\mathrm{cst}}(V)\to\mathbb R_{\ge0}$ is a function on
  polynomials.
- The function $\varphi$ is given on all of $V$ and assumed $C^\infty$ on the
  open set $V_{\mathrm{reg}}$. Its values outside $V_{\mathrm{reg}}$ play no
  role, because the derivatives at a point of $V_{\mathrm{reg}}$ depend only on
  $\varphi$ near that point. On $V_{\mathrm{reg}}$ the partial derivatives
  commute, so the order chosen in `euclideanMonomialOperator` does not matter.
- The finite family $D_1,\dots,D_m$ is a list and may contain repetitions, as
  in the source's "un nombre fini $D_1,\dots,D_n$".
- The forms $l_i$ are assumed nonzero, as in MW. Arthur allows any linear
  forms; if one of them vanishes, $B\cap V_{\mathrm{reg}}$ is empty and the
  statement is empty.
