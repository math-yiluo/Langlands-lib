# Local bounds for the two crossed Borel terms

`LeftFixedAtInfinity` means left invariance under all infinite adelic elements mapping into the compact subgroup of the Iwasawa decomposition.

`borelPoleLocal` proves `PoleLocal` for either choice of opposite Weyl signs in the ordinary rank-two Borel expansion. It uses a Hilbert basis represented by square-integrable Levi eigenforms, with the given chart and standard expansions of the two tests. Both adelic tests are assumed left invariant at infinity. The claim concerns the Gram coefficient on the diagonal of the real spectral line. Its values at zero are absolutely summable over the basis, and the norms of its difference quotients based at zero admit a summable bound on the punctured unit interval.

By `borelWeyl_support`, the crossed term vanishes unless the normalized inducing character factors through the determinant. `PoleLocal.of_support` therefore reduces to the corresponding subset of the basis. The restricted family remains orthonormal for the induced inner product, hence has the ambient Haar local Bessel estimate by `InducedOrthonormal.localBessel`.

For each test, `exists_borelTwists` and `borelCoordinates` give `SampledTwistExpansion` on that subset. Thus `SampledTwistExpansion.weylVector_squareLocal` applies to each of the two signed Weyl vectors separately. By `weylGram_inner` the required coefficient is the coroot covolume times their inner product with the second vector in the conjugate-linear slot. `VectorSquareLocal.inner` finishes the proof.
