# Regular orbital sums across stable classes

In the regular orbital comparison for Levi tests of Arthur, *A stable
trace formula III. Proof of the main theorems*, §3, pp. 39–41,
(3.10)–(3.12′), the common scalar on one stable class can be tested using
an algebraic span. Here the tests are the Hecke space on the central
height domain and the finite set of places includes all infinite places.
Fix a choice of `RegularLifts` for each regular stable class.

A `Label` is a pair $(\delta,c)$ with $c$ an ordinary orbit in $\delta$.
Write $D_{\delta,c}$ for `ordinary`, the measured integral of the
specified lift. For nonzero complex weights $r$ define `weighted` by

$$
D^r_\delta=\sum_{c\in\delta} r_{\delta,c}D_{\delta,c}.
$$

These weights allow a comparison of normalizations. No stability property
is assumed for arbitrary weights. At unit weights this gives the expansion
of the formal row of the lifts.

* `class_eq` uses completeness of both regular stable classes to show that
  a shared ordinary orbit forces equality. Thus `label_injective` recovers
  the label from the ordinary orbit. If a chosen point were in another
  orbit, the orbits would agree. `RegularArgument.independent` therefore
  proves `ordinary_independent` on the entire label set.
* `weighted_independent` expands a finite relation as one sum over the
  disjoint union of its ordinary labels. Each class is nonempty and each
  weight is nonzero, so ordinary independence forces the original
  coefficient of each class to vanish. `row_independent` specializes this
  to the sums with unit weights.
* `weighted_mem_span_iff` proves that $D^r_\delta$ is in the complex span
  of all $D^s_\epsilon$ precisely when $r_{\delta,c}=a s_{\delta,c}$
  for one nonzero scalar $a$ and all $c$ in the given class. Take a linear
  left inverse of the injective map from finitely supported ordinary
  coefficients to the space of linear forms. On the $\delta$ coordinates,
  the image of every generator is either zero or the vector of weights
  $s_{\delta,c}$. Induction on the span gives a scalar multiple for every
  element. The nonzero weights force the scalar to be nonzero for
  $D^r_\delta$. Conversely that scalar multiplies the whole sum.

The span in this criterion consists of finite linear combinations, even
when the set of stable classes is infinite.
