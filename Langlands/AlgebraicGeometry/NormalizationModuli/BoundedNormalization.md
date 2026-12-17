# The common open of a bounded map

`denominatorOpen J` is the complement of the support of the ideal sheaf
$J$. Let $\xi:Z\to X$ be bounded by $J$ with numerator $I$, in the sense
of `IsBoundedMap`. Then $\xi$ is birational. If $X\to S$ and $\xi$ are
proper, $J$ defines a relative effective Cartier divisor over $S$, and
$Z\to S$ is smooth, `IsBoundedMap.simultaneous` proves that $\xi$ is a
simultaneous normalization.

These consequences of the bounded lifting property follow by identifying
a single open on which $\xi$ is an isomorphism. On any open $U$ where $J$
becomes the unit ideal, the inclusion of $U$ has a unique lift to $Z$ by
`IsBoundedMap.existsUnique_lift`. The lift gives a section of the restriction
to $U$. Its composite with the restriction in the other order equals the
identity by `IsBoundedMap.lift_unique`, since on the inverse image of $U$
the denominator is again the unit ideal.

Every generic point lies off an effective Cartier divisor. Indeed, on an
affine chart the generic point corresponds to a minimal prime, which cannot
contain the regular local equation. Apply this on $X$ to $J$ and on $Z$ to
its extension, which is Cartier by `IsBoundedMap.cartier_comap`. Thus the
restriction over `denominatorOpen J` satisfies the generic-point criterion
`isBirational_of_isIso_morphismRestrict` without a reducedness hypothesis.
For a relative divisor, its restriction to each fibre is Cartier by
relative divisor base change. Its complement in that fibre therefore
contains the dense set of generic points. This proves the fibrewise part
of the simultaneous normalization condition.
