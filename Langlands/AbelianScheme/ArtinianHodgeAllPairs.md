# All-pairs structure classes on the cover of the de Rham cochains

A finite affine open cover can be given an order by choosing an equivalence of
its index set with a finite ordinal. `orderedCoverOfAffineCover` retains each
open image of the cover and adds this order. The tuple intersections used by
the two Čech descriptions are the same.

`structureCocycleOfAllPairs` applies the all-pairs to all-sequence map and
expresses its values in the explicit function coordinates of the Čech–de Rham
complex. For a scheme separated over the affine base, the resulting structure
class is `allPairsH1Map` of the original cocycle. The comparison
`cohomologyIso_allPairsCocycle` identifies the two derived classes, and
`structureCocycleEquiv` identifies the explicit coordinates with the
all-sequence structure-sheaf cochains.
