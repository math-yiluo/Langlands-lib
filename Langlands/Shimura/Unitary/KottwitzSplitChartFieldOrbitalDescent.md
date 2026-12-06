# Field orbital descent for one split chart factor

The group coordinates on a completed-place tensor factor give an ordered product
in the compositum field. For a unit of the fixed algebra at that product, the
tensor slice multiplies the first coordinate by the unit. Its ordered product
is the field slice point. The first coordinate also identifies the twisted
stabilizers at the tensor point and its ordered product.

`HasFieldOrbitalDescent z μH μS f` depends on two ambient Haar measures: a
Haar measure `μH` on the tensor factor group and a Haar measure `μS` on the
unit group of the fixed algebra, together with the tensor test `f`.
`exists_fieldOrbitalDescent` takes `μH`, `μS` and `f` as given. At a
semisimple cyclic norm, `μH` is a product of copies of one field Haar measure
in the cyclic coordinates. Integrating `f` along the ordered product gives a
field test for this Haar measure. Semisimple orbital descent of the field test,
with the ambient measure `μS` on the fixed-algebra units, gives an open
neighborhood `V` of zero in the fixed algebra, a clopen set `W` of norm
coefficients containing the coefficients of the original ordered product, and
one fixed-algebra test `b`. These depend on `z`, `μH`, `μS` and `f`, and are
chosen before any slice point and before the stabilizer and quotient measures.
The dependence on `μS` is genuine: scaling `μS` by a positive factor while
keeping the stabilizer measures fixed scales the compatible quotient measure of
the fixed-algebra units by the same factor. With the tensor measures fixed, a
nonzero tensor orbital integral at a point in both comparison domains then
forces the descended test to change when the factor differs from one. When
every such orbital integral vanishes, for instance for `f = 0`, the single test
`b = 0` serves every normalization of `μS`.

`HasFieldOrbitalDescent` asserts the following for every unit `u` with
`u - 1 ∈ V`. Let `z'` be the tensor slice point of `u` and `y'` its ordered
product. Suppose that the norm coefficients of `y'` (the perturbed point, not
the original one) lie in `W` and that the cyclic norm of `y'` is semisimple.
Then the tensor orbital integral at `z'` equals the additive orbital integral
of `b` at `u - 1`. The comparison assumes that the tensor quotient measure is
compatible with `μH` and the tensor stabilizer measure, that the quotient
measure of the fixed-algebra units by the centralizer of `u - 1` is compatible
with `μS` and the measure on that centralizer, that both stabilizer measures
(on the twisted stabilizer of `z'` and on the centralizer of `u - 1`) are
right-invariant Haar measures, that the two stabilizer measures have equal
pushforwards to the field matrix group, and that the
additive orbital integrands of all fixed-algebra tests are integrable.
Membership of the perturbed coefficients in `W` is part of the hypothesis:
openness of the slice and semisimplicity alone do not give the
equality for the chosen test.
