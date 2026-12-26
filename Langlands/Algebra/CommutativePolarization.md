# Polarization of products in a commutative ring

This module proves the classical polarization identity: in a commutative
ring, the alternating sum of $d$-th powers of partial sums equals $d!$ times
the product of the $d$ elements. Over a field of characteristic zero, one can
divide by $d!$ to obtain the span consequence below.

## Statements

- `sum_superset_neg_one_pow`: for a finset $R\subseteq\{1,\dots,d\}$,
  $\sum_{T\supseteq R}(-1)^{d-|T|}$ equals $1$ if $R$ is everything and $0$
  otherwise.
- `sum_neg_one_pow_mul_sum_pow` (polarization): for $x_1,\dots,x_d$ in a
  commutative ring $A$,
  \[
  \sum_{T\subseteq\{1,\dots,d\}}(-1)^{d-|T|}\Bigl(\sum_{i\in T}x_i\Bigr)^d
  = d!\,x_1\cdots x_d .
  \]
- `prod_mem_span_pow`: if $A$ is a commutative algebra over a field $K$ of
  characteristic zero and $f:V\to A$ is $K$-linear, then for
  $v_1,\dots,v_d\in V$ the product $f(v_1)\cdots f(v_d)$ lies in the
  $K$-span of the powers $f(y)^d$, $y\in V$.

## Proofs

`sum_superset_neg_one_pow`: complementation $T\mapsto T^c$ is a bijection
from the supersets of $R$ to the subsets of $R^c$, with $d-|T|=|T^c|$, so the
sum is $\sum_{u\subseteq R^c}(-1)^{|u|}$. Mathlib's
`Finset.sum_powerset_neg_one_pow_card` evaluates this to $1$ if $R^c$ is
empty and $0$ otherwise.

`sum_neg_one_pow_mul_sum_pow`: each power $(\sum_{i\in T}x_i)^d$ is expanded
as the sum over maps $p:\{1,\dots,d\}\to T$ of $\prod_k x_{p(k)}$. After
exchanging the two summations, a map $p$ contributes
$\prod_k x_{p(k)}$ times the sum of $(-1)^{d-|T|}$ over the sets $T$
containing the image of $p$. By the previous lemma this coefficient is $1$
when $p$ is surjective and $0$ otherwise. The surjective self-maps of a
finite set are its permutations, and each permutation contributes
$x_1\cdots x_d$. There are $d!$ of them.

`prod_mem_span_pow`: divide the polarization identity for the elements
$f(v_i)$ by $d!$, which is invertible in $K$. Each partial sum
$\sum_{i\in T}f(v_i)$ equals $f(\sum_{i\in T}v_i)$, and the sign
$(-1)^{d-|T|}$ is $\pm1$, so every term lies in the span of the $d$-th
powers $f(y)^d$.
