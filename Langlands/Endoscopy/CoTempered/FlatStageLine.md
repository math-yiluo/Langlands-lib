# Flat tests for induction in stages

`FlatStageLineStatement` supplies `Refinement.StageLine` for the comparison
of normalized Weyl operators used in `StageView.InnerLine`. It is a
consequence of the compact model of induction and the covariance of the
outer normalized induction.

Let $S,T$ refine a parabolic $Q=LU$ in $G$ and fix the representative
$w\in L$ and the transport from the target Levi to the source Levi.
Let $\pi_z$ be a smooth family on the source Levi on one vector space,
of the form $\pi_z(m)=\exp(z a(m))\pi_0(m)$ for a continuous additive
real height $a$. Assume the source parabolic $P$ is closed and its Levi
projection is continuous. Fix a compact open subgroup $K$ of $G$ with
$G=PK$ and a subgroup $H$ of $L$ contained in $K$.

The ambient operators $R_z$ and inner operators $J_z$ satisfy the two
Weyl integral formulas of `StageLine` on a punctured neighborhood of $s$,
with the specified measures and common multiplier $r(z)$. Assume the
following separate coefficient conditions on a set $\Omega$.

* For every ambient source family constant on $K$, every value of its
  image under $R_z$ paired with a linear functional is meromorphic on
  $\Omega$ and continuous at zero.
* `InnerFlatTests` imposes the same condition on the values at all
  $l\in L$ of $J_z$ on inner source families constant on $H$.

Then each ambient source section at zero has a single extension for
which both the ambient coefficients at $x$ and the inner coefficients
at $1$ on the slice over $x$ have these properties for every $x\in G$.
This is the simultaneous regularity clause of `StageLine`. The integral
formulas and the two separate analytic conditions are hypotheses.
