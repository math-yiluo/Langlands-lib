# Dimensions of level Hecke Hom spaces

Let `H` be a subgroup of a group `G`, and let `𝓗` be its level Hecke algebra
over a field `R`. `homCongrRight` transports a Hecke-linear map by
postcomposition with a Hecke-linear equivalence of targets. The resulting
equivalence of Hom spaces is linear over the coefficient ring.
`fixedVectorsHeckeMap` restricts a representation intertwiner to the
`H`-fixed vectors. It is Hecke-linear by `fixedVectorsMap_heckeAct`.

## Extension of scalars

`finrank_heckeHom_of_baseChange` concerns a field extension `k → L` and a
compact open level `K`. The source module `X` is finite-dimensional over `k`.
The theorem takes `L`-linear equivalences identifying `XL` and `YL` with the
scalar extensions of `X` and `Y`, compatible with the double-coset operators.
It applies `heckeHomBaseChangeEquiv` from `LevelHeckeScalarExtension` and then
`Module.finrank_baseChange` to identify
`finrank L Hom_{𝓗_L}(XL, YL)` with `finrank k Hom_{𝓗_k}(X, Y)`.

## Finite families of copies

For a finite type `I` and a family of representations `σ z` indexed by `Z`,
`heckeHomDirectSumCopiesEquiv` identifies Hecke-linear maps into the
`H`-fixed vectors of `⨁_{(i,z) ∈ I × Z} σ z` with `I`-indexed families of
Hecke-linear maps into the `H`-fixed vectors of `⨁_{z ∈ Z} σ z`. It
postcomposes with the projection onto each copy. Its inverse sums the maps
postcomposed with the corresponding inclusions. The projection–inclusion
identities and the sum of the inclusion–projection composites follow by
evaluating on the direct-sum generators.

`finrank_heckeHom_fixedVectors_directSum_copies` takes dimensions of this
equivalence using the rank formula for a finite product and
`Cardinal.toNat_mul`. The result is `Fintype.card I` times the
`Module.finrank` of the Hom space for one copy.
`finrank_heckeHom_quotientDirectSumFixedVectors_copies` gives the same
identity for direct sums of quotient representations, using the additive
group instance of `QuotientDirectSumFixedVectors`.
