# Finite trace cylinders with matching norm-multiplier images

`FiniteTwistTraceCylinders` records split exponential charts for a rational
unitary similitude group and its hermitian twist, together with a finite set of
exceptional places. Its two cylinders use the split chart images at the
exceptional places and the level-one completed order subgroups elsewhere.
`nonempty_finiteTwistTraceCylinders` constructs these data from the local trace
charts and cofinite agreement of the order-level images and trace masses.

The split chart image is compact because the two subspace balls are compact.
Their sum is compact, and its intersection with the chart domain is carried
continuously into the group. Openness follows from the split chart
construction. The finite cylinder theorem then gives compactness and openness
in the finite adelic groups.

The special unitary factor of each split chart image is nonempty and lies in
the norm-multiplier kernel. The local image therefore equals the image of the
central factor. The central images agree at exceptional places, and the order
subgroup images agree elsewhere. `FiniteTwistTraceCylinders.image_eq` applies
the local-to-adelic image theorem to these equalities.
