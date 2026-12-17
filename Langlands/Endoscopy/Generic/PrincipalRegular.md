# Regular coefficients under principal twisted transfer

`Langlands.Endoscopy.Generic.PrincipalRegularStatement` isolates the comparison
in S. Varma, *On descent and the generic packet conjecture*, proof of Theorem
6.15, p. 149, equation (6.1). It is a conditional implication for ECR1 in the
setting of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, Appendix D.1. It uses a
sufficient formulation on tests. The analytic assertions below are hypotheses
of the implication. Varma's distributional formulas motivate them but are
not being quoted as asserting this choice of test representatives.

## Tests and limits

`PrincipalTests` sends Schwartz–Bruhat tests on two spaces to allowed tests
on the twisted coset and tests on the connected group. `Matches` pulls back
the given principal matching relation. `Realizes` identifies the extended
character with a distribution $D$ on every test in the first space. It
identifies the connected packet value with a distribution $T$ on the second
space on matching pairs. In particular, if the packet index refers to the
full orthogonal group, applying this with an ordinary sum on the special
orthogonal group requires this comparison on the allowed tests. No equality
between the two packets is implicit.

`RegularChart` specifies sequences of group tests indexed by Lie algebra
tests and a family of distributions on the Lie algebra test space. In the
intended normalization the chart incorporates contraction, passage to the
group (including descent at the twisted point on the first side), measures
and removal of the common homogeneity of regular terms. The distributions
are the Fourier transforms of regular nilpotent orbital integrals, with
orbit measures and Fourier characters chosen compatibly as in Varma,
Remark 5.33 and §6.1. The definition itself requires only topological
spaces and the displayed data. For each test $x$, `A.HasLimit D c` says
that $D(A_n x)$ tends to $\sum_r c_r A_r(x)$, with $A_r$ the regular
distributions. There is a similar hypothesis for $T$ with chart $B$ and
coefficients $b_j$. Both regular families are assumed finite and linearly
independent over $\mathbb C$.

## Normalized transfer hypotheses

* `B.AdjointTests` asks, for every pair of connected regular indices, for a
  permutation taking the first to the second, realized on the distributions
  by changing tests $y\mapsto\tau y$. For each $y$, the difference
  $B_n(\tau y)-B_n(y)$ must eventually match zero on the twisted side.
  This expresses the test comparison used for adjoint invariance on p. 149.
* `A.Transfers B` asks that each $x$ have a $y$ giving eventually matching
  tests $A_n x,B_n y$ and satisfying
  $$\sum_j B_j(y)=z d\sum_r a_r A_r(x).$$
  Here $d>0$, $|z|=1$ and $|a_r|=1$. In Varma's normalizations $d$ is
  $D(\theta)^{-1/2}D_T(\theta)^{1/2}$ and $z$ is $c_{\rm trans}$.
  Proposition 6.8 gives the descent factor, Remark 6.10 separates the
  regular degree, and Propositions 6.11 and 6.13(c) describe the nonstandard
  and standard transfers contributing to this formula (pp. 146–148).

Under these hypotheses and ECR1, the statement gives, for each $j$,
$c_r=b_j(zd)a_r$ for every $r$. If some $|c_r|=d$, then $|b_j|=1$.
Corollary 5.32 (p. 144) motivates the latter input for a normalized twisted
character. The statement neither supplies that input nor identifies the
ordinary coefficients with Whittaker multiplicities.
