# The finite central product with exponential and measure comparisons

`derivedCentreProduct` constructs `CompactCentreDerivedProduct R` for a
connected linear real reductive group with compact centre. It uses the two
realizations in `DerivedReductive`, the finite covering, maximal compact
and Haar results of `DerivedCentreCover`, and the Lie maps of
`DerivedCentreLie`. The additional comparisons are as follows.

## Regularity

The map adding the derived inclusion and the central summand is a linear
equivalence. Indeed, the derived projection gives a decomposition, and
the derived Lie centre is zero. In these coordinates the adjoint action
of `d z` is the derived adjoint action of `d` together with the identity
on the Lie centre. Thus the characteristic polynomial acquires a factor
\((X-1)^n\) with `n` the dimension of the Lie centre. After substitution
of `X + 1` this shifts coefficients by `n`. Surjectivity of central
multiplication and connectedness of both groups show that the least index
with a nonzero coefficient somewhere shifts by exactly `n`. This proves
equality of the Weyl discriminants and the regularity comparison.

## Smooth functions

At each point choose a lift `(d,z)`. On its translated exponential chart,
project the Lie variable to each of the two Lie algebras and apply the
translated exponentials. These maps are smooth and multiply to the target
chart parametrization by `exp_derived_central`. Composing the given smooth
pullback with this pair gives the chart test for smoothness downstairs.
A continuous torus character composed with the exponential satisfies the
additive-to-multiplicative law, because the central Lie vectors commute.
It is smooth by `contDiff_of_continuous_of_map_add`. Translation multiplies
it by a constant and gives smoothness in each chart.

The product is the structural reduction of Borel–Wallach, *Continuous
Cohomology, Discrete Subgroups, and Representations of Reductive Groups*,
second edition (2000), II.5.1 and proof of II.5.4, printed pp. 40–41.
The comparison for individual compact Cartan subalgebras is separate
from the fields of `CompactCentreDerivedProduct`.
