# Detecting the identity of a Cartier series

Let $p$ be prime, $R$ a commutative ring of characteristic $p$, and $x$ a
`Projectable` series in `CartierSeries.C p R`. Write $x_t$ for its coefficient
at $t$. Given a ring map $f:R\to S$ to a commutative ring, `HasTrivialNorms x f`
requires the following product identity for each allowed $0<s<p$ outside
$1,p^{-1},p^{-2},\ldots$. There must be a natural number $d$ invertible in
$S$ and $d$ series over $S$ with product one whose coefficients are
$w_i(t)f(x_t)$, where each weight function satisfies $w_i(0)=w_i(s)=1$.
The data may depend on $s$. This condition isolates the part of a norm
identity needed to recover an individual coefficient.

Suppose $f$ admits an additive retraction $l$ with $l(f(a)b)=a l(b)$.
`Projectable.eq_one_of_project_eq_zero` proves that $x=1$ if the projection
of $x$ vanishes and `HasTrivialNorms x f` holds. The proof derives a common
ideal criterion from the Artin–Hasse coordinate polynomials in
`ArtinHasseWeights` and the convolution formula in `CartierSeries`.

For an ideal $J$ and $s>0$, suppose $x_qx_r\in J$ whenever $q,r>0$ and
$q+r\le s$. Then $x_s\in J$. Indeed, we can restrict to allowed $s<p$.

* For $s=p^{-i}$ take a grid of step $p^{-N}$ fine enough that the
  Artin–Hasse coordinate of index $p^{N-i}$ is the vanishing projected
  coordinate. By `coord_sub_mem`, each monomial in the difference from
  $x_s$ contains at least two positive indices with total weight at most
  $s$, so the difference lies in $J$.
* Otherwise reduce the product identity modulo the extended ideal $JS$.
  At every positive exponent up to $s$ the product coefficient is the sum
  of the individual coefficients. This follows by induction on the factors,
  since all mixed terms in the convolution vanish. At $s$ the sum is
  $d f(x_s)$, hence $f(x_s)\in JS$. Induction on the span of $f(J)$ gives
  $l(bc)\in J$ for $b\in JS$ and $c\in S$. Taking $b=f(x_s)$ and $c=1$
  proves the criterion.

Choose a nilpotent ideal $I$ and $\delta>0$ containing the small coefficients
in the sense that $x_q\in I$ for $0<q<\delta$. Induct on $n$ to extend this
bound to $0<q<n\delta$. At the next step a pair of positive exponents of
sum below $(n+1)\delta$ has its first exponent below $\delta$ or its second
below $n\delta$. Apply the criterion with $J=I$. Thus all positive
coefficients lie in $I$. A second induction applies the criterion with
$J=I^{j+1}$ using one factor in $I^j$ and one in $I$. Nilpotence gives the
vanishing of every positive coefficient. The constant term is one by
normalization.
