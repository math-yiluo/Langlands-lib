# Transport of scalar-extended rational Tate maps

`extendRationalTateHomMapAt_baseChange` identifies the Tate map
of a pulled-back homomorphism with the Tate map over the
original base at the image of the test scheme.
`extendRationalTateHomMapAt_congr_scheme` transports the Tate
map by isomorphisms of the source and target abelian schemes.
In both cases the identification is conjugation by linear
equivalences of the two rational Tate modules.

The base-change identity on pure tensors is naturality for
rational homomorphisms. The isomorphism identity on pure
tensors follows from functoriality of the rational Tate action.
Tensor induction then proves each identity on the whole
scalar extension. These identities transport the comparison
in Kottwitz, *Points on some Shimura varieties over finite
fields*, §10, Lemma 10.7, p. 406, between a finite model and
its geometric fibre. [Kottwitz](https://doi.org/10.2307/2152772)
