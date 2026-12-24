# Bounded lifts for the rational indicator

Let $q:G\to Q$ be a global central extension with induced kernel. For a
component $i$ of $G$ and a point $x$ in the corresponding component of
$Q(F)$, `q.BoundedLift S i x s` requires that $q_i(s)=x$ and that the
localization of $s$ belong to some compact subgroup at each place outside
$S$. This is a condition on rational points before taking conjugacy classes.
The application is to the rational indicator of Arthur, *A stable trace
formula II*, §1, (1.4).

Take $S$ containing the infinite places and levels $K_v$ hyperspecial
outside $S$. Assume the distinguished integral subgroups are contained in
$K_v$ at almost all places. In particular one may change the distinguished
levels at finitely many places when the resulting levels meet the
hyperspecial condition. Every rational section is almost everywhere
integral by `IntegralLevels`. Surjectivity on rational points and naturality
then give `localSection_mem_quotientLevels` for the images $q_i(K_v)$.

* `eventually_boundedLift` uses `InducedClassNumberStatement`. Choose the
  finite set for `eventually_trivialOutsideClasses` using the common kernel
  before specifying $i$, $K$ or $x$. For every larger $S$ as above, a
  nonzero quotient indicator gives a bounded lift by `BoundedLift` and
  `GlobalKGroup.boundedOutside_iff`.
* `weight_eq_of_boundedLift` applies the ellipticity and level comparisons
  to **any** bounded lift, using `RationalComponentRatioStatement` for the
  neutral centralizer identification. It needs no class number hypothesis.
* Combining both, `eventually_weight_ne_zero_iff` identifies the nonzero
  quotient indicator with the existence of a bounded lift which is elliptic
  and adelically conjugate into the levels away from $S$. No semisimplicity
  assertion about that lift is needed for the indicator comparison.
