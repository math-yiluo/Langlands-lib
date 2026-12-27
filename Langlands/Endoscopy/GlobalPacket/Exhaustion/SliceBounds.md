# Left translation bounds for individual separated factors

`sliceCompact` pulls the image of the global infinite compact subgroup
back along the one-place inclusion. Its elements are exactly those elements
of the local group whose adelic extension by the identity belongs to that
image.

`SliceBoundsStatement` fixes a Hecke bound and an adelic Haar factorization
in the ordinary `HeckeDiscrete` setting. Each `sliceCompact` is compact.
There are finite-dimensional spaces of functions on these subgroups and
open subgroups at the finite places, uniform over all nonzero symmetric
tests with the given bound and all their normalized separated presentations.
Every factor at a displayed place is continuous with compact support.
At a displayed infinite place all its left translates, viewed as functions of
the translating element of `sliceCompact`, belong to the corresponding
finite-dimensional space. At a displayed finite place the factor is invariant
on the left by the corresponding open subgroup.

The nonzero hypothesis lets one recover a factor by holding the other
coordinates fixed. Without it an identically zero factor could mask arbitrary
functions at other places. This internal result transfers the conditions of
`HeckeData.HasBound` to the inputs of `LocalRangeStatement` for the restricted
Hecke comparisons in Arthur, *The Endoscopic Classification of Representations*,
§1.5, pp. 45–46, and Mok, arXiv:1206.0882v5, §2.5, pp. 34–35.
