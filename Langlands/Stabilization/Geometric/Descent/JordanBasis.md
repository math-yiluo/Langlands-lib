# Completeness of a Jordan-normalized family

Arthur, *A stable trace formula II. Global descent formulas*, §1,
pp. 11–12 and 14, uses a basis constructed from the semisimple and
unipotent coordinates. This module separates a choice of normalization
from the linear argument proving completeness on a fixed slice.

Let $P$ give transport along ordinary or stable orbital germs. Let $B$
be an ambient family of linear forms on tests. `P.transported` is the
range of transport on the corresponding unipotent coordinates. The two
assumptions of `P.BasisOn B` are as follows.

* Transported coordinate forms occur in the chosen family with their
  specified normalization.
* Each $B_i$ descends to a form in the **span** of the unipotent
  coordinates. This means agreement for all pairs of tests with equal
  regular germs.

The second assumption permits arbitrary finite linear combinations,
including nonorbital unipotent distributions. The proof of
`span_transport` proceeds by span induction. Agreement on tests is
preserved by zero, addition and scalar multiplication. On the generators
it is the evaluation formula for germ transport. Every ambient test has
a descendant test with equal germ, so an agreeing ambient form is unique.
It follows that each $B_i$ belongs to the span of `P.transported`.
If $B_i$ were absent, the first assumption would put it in the span of
the other $B_j$. Linear independence excludes this. `BasisOn.range_eq`
therefore gives equality of the two sets of forms.

`transported_ordinary` and `transported_stable` express these sets as
ranges over unipotent labels. The auxiliary `orbitLabelEquiv` identifies
the set of orbits with the ambient indexing type whenever equality of
orbit sets is equivalent to equality of transported forms, their range
is the range of $B$, and $B$ is injective. Its value is characterized by
equality of the corresponding forms.
