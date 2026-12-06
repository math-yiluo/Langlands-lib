# Pullback of a p-adic pair Euler factor

`PadicPairEulerFieldPullbackStatement` transports a symmetric Rankin–Selberg
polynomial from a p-adic model to an isomorphic nonarchimedean local field.
The map on each general linear group is the entrywise field map at equal
ranks, expressed by `GeneralLinear.rankFieldMap`. The additive character
is pulled back and the additive Haar measure is pushed forward along the
inverse field isomorphism.

The proof uses the equality of the residue normalizations of the
canonical p-adic model and its local-field instance. Reading the larger
rank first reduces the comparison to
`RankinSelberg.FieldTransport.isLocalPairLPolynomial_comp_iff`, which
transports the normalized JPSS integral generator.

`isTempered_of_rankFieldMap` transports temperedness in the other direction.
Pullback along the inverse topological group isomorphism recovers the
original action, and temperedness is preserved by that pullback.
