# The level orbit of a shifted period lattice

`periodTranslate` is the inverse image of the period reference lattice under
right multiplication by the first component of a similitude \(x\). Thus it
is the integral locus in the coordinates translated by \(x^{-1}\).

Inclusion of the translate for \(x\) in the one for \(y\) says exactly that
\(x^{-1}y\) acts on the right of the reference lattice. Under the
hyperspecial level identification, `periodRightOrder_eq` identifies this
order with the test order. Applying inclusion in both directions yields
`periodTranslate_eq_iff`.

For a twisted centralizer element \(d\) and a backward shift \(b\), the
identity \(d\delta=\delta\sigma(d)\) shows that the Frobenius of
\((d b(x))^{-1} b(y)\) is \((dx)^{-1}y\). Membership in the extension level
is invariant under Frobenius by `twist_mem_level_iff`. Iterating gives
`markingBack_level_iff`, and `shifted_periodTranslate_iff` translates this
identity to a comparison of integral loci. In particular the action of
\(d\) on an argument of the first integral locus is right multiplication.
