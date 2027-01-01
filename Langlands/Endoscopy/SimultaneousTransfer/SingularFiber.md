# Pointwise support at an exceptional Levi row

For local matching data $A$ and a rational point $z$ of the base target,
`A.singularFiber z` consists of the source points $p$ with $(p,z)$ a
singular limiting pair. Over a characteristic-zero nonarchimedean local
field this is a closed subset of the singular source projection, by
continuity of $p\mapsto(p,z)$ and closedness of the singular pair locus.
If a test vanishes on this fiber, the active boundary of its orbital
class misses $z$ by `activeBoundary_pair`.

## Two support statements

Assume `RowLaws` and fix a target Levi inclusion $W$. For a regular
auxiliary Levi point $d$ write $z$ for `W.downPoint d.val`.

* `closure_of_restrict` starts with an ambient solution $y$ for the
  source class $x$. If the stable evaluation at $d$ of the restriction
  of $y$ is nonzero, then $z$ lies in the closure of the ambient active
  locus of $x$. Indeed, the lower stable evaluation stays nonzero nearby.
  On the dense set of ambient rows this evaluation is given by the
  ambient matching sum, which must have a nonzero term. Continuity of
  `downPoint` gives the assertion. This implication uses no lower norm
  data.
* `closure_of_lower` assumes a source Levi inclusion, lower matching data
  and `LeviMatching.Compatible`, with $d$ now a lower row. The same closure
  assertion holds if even one lower matching source term for the constant
  term of $x$ is active. Such activity persists on an open neighborhood.
  On the dense common rows the comparison of matching classes and the
  defining evaluation of the constant term give ambient activity. This
  argument allows cancellation in the lower sum.

## Restriction equation

`restrict_off_boundary` gives the lower equation at every row whose
projection misses the active boundary of $x$. For a strong projection,
apply the common-row comparison. Otherwise the two support statements
force both sides to vanish separately.

In particular, for a non-strong projection, `restrict_fiber_eq` shows
that two source tests agreeing on this one singular fiber and admitting
ambient solutions give the same restricted stable evaluation and the
same lower matching sum, respectively. Apply the two vanishings to the
difference of the tests and solutions. This is a localization of the
comparison in Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, I.4.11(i), pp. 95–96. It requires neither lower factor variation
nor a global compact bound on the active classes. Equality between the two
sides at points of the active boundary is a separate question.
