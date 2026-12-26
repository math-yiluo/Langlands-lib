# Rapid decay on a quotient of a height lattice

In Arthur, *A stable trace formula III*, §4, proof of Lemma 4.3,
printed pp. 56–57, the unnumbered fibre integral on p. 56 has one
factor at an exceptional finite place and compact support in the other
variables modulo central heights. The required local estimate concerns
**quotient** heights. The lemmas here justify discrete summation and
smoothing for that estimate. They use counting measure and translate by
subtraction. No comparison with an adelic Haar measure is implicit.

Let $L$ be a discrete additive subgroup of a finite-dimensional real
normed space $E$ and $P$ any subgroup of $L$. Use the quotient norm
on $Q=L/P$, so $\|x\|$ is the infimum of the norms of its lifts.
`rapidSequences` is the complex submodule of functions $a$ for which
$|a(x)|(1+\|x\|)^k$ is bounded for each nonnegative integer $k$.
This definition works even when $Q$ has torsion. Finite support suffices.

* `Rapid.fibre_decay` allows a sum over any subset of the lifts of each
  $x$, indexed injectively. The absolute values of the summands must be
  bounded by the absolute values of a single rapidly decreasing sequence
  on $L$ at the corresponding lifts. Then the sums converge absolutely
  and form a rapidly decreasing sequence on $Q$. Each weighted sum is
  bounded by the corresponding absolute moment on $L$, since projection
  decreases the norm. In particular unit complex phases are harmless.
* `quotient_moments` proves summability of every polynomially weighted
  absolute moment on $Q$. Choose one lift $s(x)$ with
  $\|s(x)\|<1+\|x\|$. For $n=\operatorname{rank}_{\mathbb Z}L+1$,
  use the bound of order $k+n$ to dominate the moment of order $k$ by
  $C\|s(x)\|^{-n}$ away from the possible zero lift. The lifts are
  distinct, and the inverse power is summable on the discrete group.
* Suppose $F:E\to V$ is continuous real linear and $F|_L$ factors
  through $z:Q\to V$. The same lifts give
  $1+\|z(x)\|\le(1+\|F\|)(1+\|x\|)$. `quotient_smooth` applies
  `schwartz_translates` with the resulting moment estimates. For any
  Schwartz function $g$ on $V$, it produces a Schwartz function with
  values $\sum_{x\in Q}a(x)g(t-z(x))$.
