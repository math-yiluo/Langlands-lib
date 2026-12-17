# Removing the outside unit from a bounded cover test

Let $D$ be restricted product cocycle data with base levels $J_i$, quotient map
$q$ from the restricted local covers, and coefficient character $\varepsilon$.
Write $x_S$ for the family obtained by keeping only the coordinates in $S$.
The function `outsideUnit` is zero unless every base coordinate of $x$ outside
$S$ belongs to its level. Otherwise it is the inverse character of the central
coordinate of $q(x_{S^c})$, which is the product of the outside central
coordinates. Its value on a family of lifted levels is one.

On the KP cover, `KPTraceCoverData.eventually_factor_outsideUnit` proves that
for a prescribed compact support bound and two-sided finite level, every
anti-genuine smooth test $f$ satisfying these bounds has
$$
f(q(x))=\operatorname{outsideUnit}(\varepsilon,S,x)\,f(q(x_S))
$$
for every family $x$ and all sufficiently large finite sets $S$ of places.
The threshold for $S$ depends only on the bounds. This gives a common set of
places in particular for the tests of `KPUnipotentDualTests`.

The argument is internal to the restricted product model. The images under the
open quotient map of the families satisfying all open lifted levels outside a
finite set form a directed open cover. Compactness and eventual openness give
a uniform bound for integrality of the projected support. The neighborhood
result in `AdelicLevelNeighborhoods` and triviality of the archimedean image of
the lifted levels put the outside level inside the prescribed subgroup.
Finally, `factor_outsideUnit` uses the product decomposition in
`PlaceSetRestriction`. In the integral case the section of the outside base
family lies in the outside lifted level, so right invariance removes it and
anti-genuineness evaluates the remaining central element. In the other case
the support condition gives zero. This pointwise result makes no assertion
about quotient measure normalizations.
