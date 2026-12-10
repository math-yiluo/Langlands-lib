# Selected idèles and their power classes

`kpSelectedPlaceIdele` assembles local multiplicative elements at all infinite places and at the finite places in \(S\). Its components outside \(S\) are one. The norm formula removes these components from the idelic absolute value. At the infinite places the local norms retain their real or complex multiplicities.

If two tuples have the same local power classes, the quotient of their assembled idèles is an idelic power. The proof assembles a tuple of local roots and checks the equality at every place, using one outside \(S\).

`kpSelectedPlaceClassSum` reindexes a sum over supported idèle classes by the product of the selected local power classes. The quotient isomorphism `supportedIdeleQuotientEquivLocalPowerClasses` sends the assembled idèle class to the tuple of local classes. The proof composes its inverse with inversion on the supported quotient. This reindexing applies to the simple-root sum in Kazhdan and Patterson, *Metaplectic forms*, § II.1, in which the signed Bruhat factorization produces inverse tail coordinates.
