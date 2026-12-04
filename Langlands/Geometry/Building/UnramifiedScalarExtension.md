# Scalar extension through the unramified fixed buildings

This module builds the reduced-building map for a finite separable extension
`ℓ/k` from a map between the buildings over two larger fields. In the
intended application these are the maximal unramified extensions `K` of `k`
and `L` of `ℓ`. Here the building over `k` is the fixed locus of a
semilinear Galois action on the building over `K`, and likewise over `ℓ`
and `L`.

## Fixed-locus data

`UnramifiedBuildingFixedLocus B C` packages the following data, for a field
extension `U/k`, reduced-building data `B` for `G` over `k`, and
reduced-building data `C` for `G ×ₖ U` over `U`.

* `action`: a homomorphism from `U ≃ₐ[k] U` to the permutations of the
  reduced building of `C`. It is semilinear: the action of `σ` carries
  `g • x` to `σ(g) • σ(x)`, where `σ(g)` is `rationalConjugate k U G σ g`.
* `embedding`: an injective map from the reduced building of `B` to that of
  `C`, equivariant for `rationalExtend k U G`.
* `range_fixed`: the image of `embedding` is exactly the set of points fixed
  by every `σ`.

The structure records these properties for the given data and does not
construct them.

## The descended extension

The setting is a tower in which `ℓ/k` is finite separable, `K/k` is normal,
and `K` and `ℓ` both embed in `L` over `k`. The field `k` carries a
surjective discrete valuation `v` with Henselian valuation ring. `C` is
building data for `G ×ₖ ℓ` with the integer-normalized valuation
`henselianExtensionValuation hv hH ℓ`. `BK` is building data for `G ×ₖ K`,
and `CL` is building data for the iterated base change of `G` to `ℓ` and
then `L`. The inputs are fixed-locus data `dK` for `B` in `BK` and `dL` for
`C` in `CL`, together with an embedding `U` of reduced buildings from `BK` to
`CL`.

* `unramifiedScalarPointExtension G` maps rational points of `G ×ₖ K` to
  rational points of the iterated base change. It extends coefficients from
  `K` to `L` and then applies the inverse of the tower comparison
  `towerBaseChangeIso k ℓ L G`.
  `unramifiedScalarPointExtension_rationalExtend` shows that it sends the
  extension of a rational point of `G` to its successive extension through
  `ℓ`.
* The hypothesis `hU` asks that `U` be equivariant for this point map. The
  hypothesis `hσ` asks that `U` intertwine the action of each `σ` in
  `L ≃ₐ[ℓ] L` with the action of its restriction to `K`.
* `scalarExtensionOfUnramifiedDescent` is the resulting
  `FiniteSeparableBuildingExtension B ℓ`. Its valuation is
  `henselianExtensionValuation hv hH ℓ`, its ramification index is
  `henselianRamificationIndex hv hH ℓ`, and its target is `C`. The image of
  `B` under `dK.embedding` followed by `U` consists of points fixed by every
  `σ` in `L ≃ₐ[ℓ] L`, because `hσ` reduces this to fixedness under the
  restriction of `σ` to `K`. It therefore lies in the image of
  `dL.embedding`, and the embedding is the unique factorization through
  `dL.embedding`. Its equivariance for `rationalExtend k ℓ G` follows from
  `hU` and the point comparison above.
* `scalarExtensionOfUnramifiedDescent_comp` states that the square formed by
  `dK.embedding`, `U`, `dL.embedding` and the descended embedding commutes.
  `eq_scalarExtensionOfUnramifiedDescent` states that any map making this
  square commute equals the descended embedding.

The module does not construct `U` and does not prove that the result is
independent of the choices.

## Local fields

`exists_unramifiedBuildingFixedLocus_of_localField` treats a connected
reductive group `G` over a nonarchimedean local field `F`. The unramified
descent part of `bruhatTitsCompletionCertificate` provides building data `B`
over `F` with the normalized valuation, building data `C` over the maximal
unramified extension `inertiaFixedField F`, and fixed-locus data for `B` in
`C`. The action is the coefficient action of the Galois group on the
Galois-stable apartment class. The embedding is the unramified-descent
embedding of the certificate, precomposed with the identification
`IntegerValuationBuildingData.ofLocalBuildingEquiv` of the local building
data with integer-valued building data.

## Source

Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach*, §7.11, opening
paragraph, takes a separable extension `ℓ/k`, a maximal unramified extension
`L` of `ℓ`, and the maximal unramified extension `K` of `k` contained in `L`.
They note that restriction identifies `Gal(L/ℓ)` with a subgroup of
`Gal(K/k)`, and that the embedding of the building of `G ×ₖ K` into that of
`G ×ₖ L` from §7.9.2 induces an embedding of the building of `G` into that of
`G ×ₖ ℓ`. The fixed-locus data express the unramified descent of
Axiom 4.1.27, under which the building over `k` is the Galois-fixed part of
the building over `K`. The hypothesis `hσ` is the compatibility of the upper
embedding with this restriction of automorphisms.
