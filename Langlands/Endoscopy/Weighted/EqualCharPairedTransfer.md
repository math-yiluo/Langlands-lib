# Transfer from the equal-characteristic local identity

`EqualCharPairedTransferStatement` compares two fields with compatible label
fields over the same finite field $k$. The first field has characteristic
$p=\operatorname{char}(k)$ and the second may have mixed characteristic.
The two data are related by a nonstandard isogeny with common action and
Levi pair. Local stable families on each side in both fields use the specified
frame and its transport by `realPush`.

For $p$ strictly above `pairedPrimeBound ψ`, the assertion first gives the
combined good prime condition, unit conditions in both separable closures,
and maps on all regular parameters inducing the toral comparison.
`PairedMatching` gives coverage in both directions and compatibility with
integrality. The assertion chooses measure systems on the four given local
families. These use reduction measures at all parameters and corresponding
measures at all pairs on the two graphs.

Assume now that each side uses the same induced diagram across fields, all
families are unramified, and weighted facet independence, the ordinary kernel
statement and toral integrality hold in the displayed universes. Then both
stable values agree exactly at every pair with matching label, for the chosen
measures. This follows from the compact mass comparison of `RegularFacet`
and the node comparisons used in `PairedAtTransfer`.

With an invariant frame, the equal-characteristic `PairedLocalIdentity` on
the chosen families implies the full regular identity in the second field,
including the nonintegral locus. It also gives the equation at every pair
satisfying `PairedAt` for the **original** second-field families and measures.
The latter implication uses the common rescaling from `PairedAtTransfer`.
The statement uses `PairedLocalIdentity` in the form of `PairedLocal` and
does not assert the local geometric inputs or the existence of the four
underlying families.
