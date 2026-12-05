# The numerical type of the closed fibre of a regular model

The reduced components and their invertible ideals define the
intersection matrix. The orders of the special-fibre equation at the
component generic points are the multiplicities and give the kernel
vector of the matrix. The cohomology of each component over its field
of constants gives its genus. The Euler-characteristic formula for
the special fibre then identifies the numerical genus with that of
the generic curve. A rational point of the generic curve supplies a
component of multiplicity one and constant-field degree one.

The exceptional-component exclusion eliminates the genus-zero
components whose self-intersection is the negative of the
constant-field degree. This gives numerical minimality from relative
minimality.

The construction follows the Stacks Project, *Semistable Reduction*,
version ed88ff78, Lemmas 9.6–9.7, 11.3–11.5 and 11.7.
[Lemma 11.3](https://stacks.math.columbia.edu/tag/0CA4)

`regularModelNumericalData_of_noMinusOneComponent` carries out this construction
from the exclusion `MinimalRegularModelNoMinusOneComponentStatement`.
`regularModelNumericalData` proves `RegularModelNumericalDataStatement` by
supplying that exclusion from `minimalRegularModelNoMinusOneComponent`.
