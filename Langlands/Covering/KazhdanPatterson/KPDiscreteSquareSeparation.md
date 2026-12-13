# Separating a signed sum of squared norms

This module proves the separation argument for the abstract data in
[the discrete moment statement](KPRankTwoDiscreteMomentStatement.md).
It combines three independent facts.

* `KPCommonLinearSpectrum.subsingleton` applies the Euler constituent recovery
  part of `cuspidalSpectralRigidity` to the attached systems. Equality of
  almost all Euler polynomials implies equality of the isobaric data, and
  injectivity gives equality of the linear indices.
* `KPDiscreteHeckeMoment.hasSum` recovers the zero sum of the distinguished
  coefficients. The empty product gives summability of the full family.
  For a nonempty distinguished family, `boundedCharacterSeparation` isolates
  the common character system of any one member. The distinguished indices
  map bijectively to that fiber since each auxiliary character differs
  somewhere. The empty case follows from the empty sum.
* `KPDiscreteSquareComparison.hasSum` removes labels, phases and infinite
  factors from the resulting sums. It assumes a nonempty covering family
  $I$, at most one linear index and, for each $i\in I$, a finite test whose
  coefficients $a_k$ are natural numbers with $a_i\ne 0$.

For this last step choose a test at infinity with $u_i(t)\ne 0$. At the label
of $i$, the finite test above gives a strictly positive summand. In the
absence of a linear term at that label, the remaining summands would all be
nonnegative and have sum zero. Thus a linear index exists at each covering
label. Uniqueness gives a single index $l$ and a common label.

Splitting off $l$ yields, for the same finite test and arbitrary $s$,
$$
 \sum_{j\in I}a_j\|u_j(s)\|^2=z_l a_l\|u_l(s)\|^2.
$$
Taking norms and using $|z_l|=1$ bounds every summand by
$a_l\|u_l(s)\|^2$. At $s=t$ the sum is positive, forcing $z_l=1$.
Since $a_i\ge 1$, each coordinate of $u_i(s)$ has norm bounded by
$\sqrt{a_l}\|u_l(s)\|$. If the two norm functions differed, the intertwiner
hypothesis would rule out every nonzero bounded intertwiner from the action
for $l$ to that for $i$. Joint translation of the tests then allows
`hilbertSumIntertwinerDomination` to show that each coordinate map of $u_i$
vanishes, contradicting $u_i\ne 0$.

All the norm functions therefore agree. At a test where one is nonzero,
the common square cancels in the `HasSum` identity for every finite test.
This argument uses the abstract hypotheses on the actions and tests and
requires no choice of a particular group at infinity.
