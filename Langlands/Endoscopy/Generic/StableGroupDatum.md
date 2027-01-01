# Stable orbital data on the auxiliary group

For `Tempered.DirectProduct.Geometry` over a nonarchimedean local field
of characteristic zero, take all indices in the strong locus on the
auxiliary group J. `StableGroupDatumStatement` identifies the stable
relation at each such index with `ChartRows.groupClass`. The two
conventions use geometric conjugacy over the algebraic and separable
closures respectively. Every rational conjugacy orbit in any of these
classes is closed in J(F).

For a two-sided Haar measure on J(F), the statement asserts the existence
of a finite transversal in each class together with centralizer and
compatible quotient measures. The resulting identity-twist datum has
factor one. For every normalized choice, allowing arbitrary factors,
the orbital sums are distributions. They act linearly on contracting
chart tests after any fixed linear endomorphism of the group test space,
in the sense of `EventuallyLinear`. The threshold for a fixed combination
of two tests works for all strong indices at once.

This result connects the strong norm locus and stable representatives of
`SimultaneousTransfer` to the ordinary rows of `StableRescaling` and the
linearity required by `PrincipalCosets`. It applies also at strong
indices with no rational source match. It does not require prescribing
the stable transfer or the exponential comparison.
