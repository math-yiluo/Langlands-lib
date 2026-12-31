# Evaluating the terms of the extension argument

In Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, X.3.7, pp. 1170–1171, the local terms of the second key
hypothesis vanish away from a distinguished fibre by descent. This
module isolates the implication for the matching regular classes on
one test at each place. It uses the real and finite transfer sums of
X.3.5, pp. 1164–1165, and the balance of X.7.7, p. 1240.

`Data` includes an `InfiniteKeys.Sample` for a proper adelic Levi map.
It requires finite coverage, realization of the finite epsilon maps,
and regularity in the ambient comparison for each representative of
the finite transfer sums. The finite test has nonzero transferred
constant term everywhere in the finite level. At each infinite place
one has a real chart, auxiliary point and test reading the two stable
integrals of the sample, with the local smoothness and density inputs
of `InfiniteKeys`.

The indices are the infinite places together with the finite places of
the level. `ordinary` and `changed` are the transferred constant term
and the transferred epsilon evaluation. `Agrees` at an index requires
equality of the endoscopic and ordinary invariant weighted integrals
on this test at each contributing representative. At infinity this is
required for every decomposition of the point by the transfer map.
The geometric descent supplying these equalities is a separate input.

Given the named comparison and isolation results in `Inputs`,
`TestedPlaces.Statement` says that the ordinary values are all nonzero.
At an index satisfying `Agrees`, both the changed value and its ratio
to the ordinary value vanish. The ratios are the finite and infinite
local multipliers for any system satisfying the finite key and any
canonical real multipliers. Their sum over all indices is zero.
