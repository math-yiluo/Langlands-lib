# Central extension of the Cartan identity-component formula

Let \(B\) be an elliptic Cartan and let \(H=({}^0G)^0\). The subgroup
`rhoCoverOnCartanIdentityComponent` lies above \(B^0\) in the \(\rho\)-cover.
The map `rhoCoverCartanComponentInclusion` includes it in the restricted
cover above \(B\cap H\).

`exists_identityComponentCartanAlternant_of_central_covariance` starts
with a function on that restricted cover whose regular values transform
under central lifts by a character \(\omega\). It assumes the function
is a scalar times a subgroup Weyl alternant on regular lifts of \(B^0\).
It gives a continuous genuine character whose subgroup alternant, up to
a scalar, agrees with the function on all regular lifts of \(B\cap H\).

The proof uses the central product in `EllipticCartanCentralProduct` and
the central lift in `EllipticRhoCoverCentralProduct`. The Weyl action
fixes the central lifts and preserves the cover above \(B^0\). At a
nonzero regular value over \(B^0\), cancellation shows that \(\omega\)
and the numerator character agree on the intersection. Their product
therefore descends through the central multiplication map, and
restriction to the open subgroup above \(B^0\) proves continuity at the
identity. The sign lies in this subgroup, so the extension remains
genuine. Central covariance propagates the formula to all regular
lifts, including the case when every regular value over \(B^0\) vanishes.
