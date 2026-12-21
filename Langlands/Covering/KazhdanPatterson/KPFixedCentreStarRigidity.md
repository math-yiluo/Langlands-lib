# From lifting on listed types to lifting at all finite places

Fix an orthogonal expansion of one central sector and local models for
its summands. `HasListedWeakLifts` allows a separate finite list of
indices at every finite place. It requires a single weak lift matching
at $a$ with nonzero star value at $b$ which also lifts at every $v\ne b$
where its local type occurs on the list. The lift may depend on the lists.

`HasSectorOrbitalProducts.listed` specializes `eventually_selection` at
one sufficiently large finite set $Z$. In the avoidance conclusion the
exceptional set is $\{b\}\cup (Z\setminus\{a,b\})$, which omits $a$.
Lifting outside it implies cofinite lifting as well as lifting at $a$.
The test at $b$ gives the required nonzero star value. This argument uses
the finite list conclusion alone, without a finiteness assumption on
slices of the spectrum.

The following deduction from the orthogonality bound is internal to this
formulation of the selection problem.

* `HasListedWeakLifts.outside` takes a weak lift in the expansion that is
  elliptic at $a$ and has a nonzero star value at $b$. List just its
  index at every place. `HasStarMultiplicityBound.eq` identifies the
  newly selected summand with the given one. Since its own type is
  listed everywhere, it lifts off $b$.
* `HasListedWeakLifts.full` uses the selection property and the bound
  for both $(a,b)$ and $(a,w)$, with $b\ne w$. Start with empty lists
  for $(a,b)$. Lifting at the discrete series place $a$ gives the
  ellipticity needed for the preceding argument, hence lifting off $b$.
  In particular this gives lifting at the discrete series place $w$.
  `star_of_elliptic` gives the nonzero star value at $w$ under unitary
  central action. The preceding argument with $(a,w)$ now gives lifting
  at $b$ for the same summand.

The two orthogonality bounds are hypotheses throughout this deduction.
