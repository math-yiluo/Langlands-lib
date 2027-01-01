# Descent of the two distributions at an exceptional row

Fix local matching data $A$ and `RowLaws` over a characteristic-zero
nonarchimedean local field. Let $W$ be a target Levi inclusion. At a
regular auxiliary Levi point $d$ whose ambient projection $z$ is outside
the strong locus of $A$, put $P=A.\mathrm{singularFiber}(z)$. This is a
closed subset of the rational source group. The distributions here are
complex linear forms on locally constant compactly supported tests.

* `lowerDistribution` uses a source Levi $L$, lower matching data $D$
  compatible with the inclusions, and a lower row over $d$. Its value
  on the restriction of $f$ to $P$ is the lower matching sum at that row
  on the normalized constant term of the orbital class of $f$. This
  construction requires no existence theorem for ambient transfers.
* `restrictionDistribution` uses an ambient transfer supplied by
  `A.rows.ExistsMatches` and descent. Its value on the same restricted
  test is the evaluation at $d$ of the stable restriction of the ambient
  transfer of the class of $f$. It uses no lower matching data or source
  Levi.

For each construction the corresponding ambient linear functional
vanishes on tests zero on $P$, by the pointwise support theorems in
`SingularFiber`. Apply `Distribution.closedPushforwardSupportedEquiv`
in reverse to descend that functional to $P$. The application formulas
follow from the inverse identity. The source topology satisfies the
required total disconnectedness by the local field rational point theorem.

`solves_iff_fiber_distributions` assumes both sets of inputs. The
restriction equation for all source classes and all lower rows is
equivalent to equality of these distributions for each lower row with
non-strong ambient projection. One direction uses injectivity of the
closed pushforward on distributions and the ambient equation for all
source classes. Conversely, represent a source class by a test and use
the application formulas on non-strong projections. On strong projections
use the common-row comparison `restrict_at_strong`.

`lower_eventually_eq` proves that even the germ of the lower sums on
constant terms depends only on the test on $P$, without ambient transfer
existence. For the difference of two extensions, $z$ lies outside the
closure of the active locus. The same exclusion holds near $d$ by
continuity of the projection. `closure_of_lower` then rules out every
active lower term there.

These are derived comparisons for Mœglin–Waldspurger, *Stabilisation de
la formule des traces tordue*, I.4.11(i), pp. 95–96. The equivalence
isolates the remaining distribution identities and does not assume lower
factor variation.
