# Original tests and regular stable orbital integrals

For comparison of the Levi terms in Arthur, *A stable trace formula I.
General expansions*, §10, pp. 139–140, original tests in two presentations
can be compared after pullback to a common one. The following criterion
uses the stable orbital sum of §1, (1.6), with the ordinary orbital
normalizations in the common basis. The separation into places is an
auxiliary argument for this comparison.

## The joint infinite pattern

Fix a regular stable class \(\delta\) over \(V\) containing all infinite
places. `RegularOrbit.admissible_of_infinite` starts from a compatible
tuple of local orbits. Keep the infinite coordinates of the witnessing
point and replace its finite coordinates by representatives of the new
tuple. The finite component indices are unique. The resulting component
pattern is still that of a point in the stable class, so `compatible_iff`
gives admissibility for the new tuple.

Consequently `allowedEquiv` splits the allowed tuples into a free choice
of one ordinary factor at each finite place and one simultaneous pattern
from `InfinitePatterns`. This last set is the image of the allowed
tuples under restriction to the infinite places. Composing with the
ordinary orbit equivalence gives `patternsEquiv`. This also works when
the finite part is empty. No independence of the infinite places or
singleton hypothesis on the global component set is needed.

## The stable comparison

`values` reads off the ordinary orbital integrals in these coordinates.
Their sum is the regular stable sum by reindexing. For a test obtained
by height restriction, `measured_value` computes each entry from the
full integral with the inverse measure ratio, by the measured coordinate
formula and restriction of the height integral.

`Factors` has one array per finite place and a joint infinite array.
`Factors.Match` compares their local sums up to nonzero scalars whose
product is one. Expanding the product of the finite sums and then
summing the joint array proves equality of the two total sums. By
linearity the sum annihilates the span `differences` of these product
differences.

`OriginalTest.agree_of_regular` takes two tensor changes to the same
presentation, regular normalization there, and membership of the
difference of the pulled orbital arrays in this span separately for
each regular stable class. The stable kernel description gives agreement
of the original tests. This criterion still requires establishing the
local comparisons for the tests in question. It imposes no decomposition
of a general archimedean test into pure tensors.
