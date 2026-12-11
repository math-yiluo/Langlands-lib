# Finite-place normalized intertwining integrals in the adelic star model

`KPFinitePlaceStarIntegralNormalizationStatement` concerns a smooth section of the local star inducing character at a finite place \(v\). The star character extends the adelic power-center character with exponent \(\ell\), and the Hecke characters \(\chi_{ij}\) present the corresponding root-power characters. The section lies in `kpLocalInducedFunctions`, whose covariance includes the Borel half-modulus.

For a Weyl permutation \(w\), the local factor `kpIntertwiningLocalFactor` uses a lift of \(w^{-1}\), an arbitrary evaluation point, and the flat deformation indexed by \(\nu\). Integrate this factor in the adelic local inversion coordinates against the product of a chosen additive Haar measure on the local field. For every inversion \((i,j)\) of \(w\), impose
\[
\ell_j+\operatorname{Re}\nu_j<\ell_i+\operatorname{Re}\nu_i.
\]
The integral is absolutely convergent on this chamber. Its product with
\[
\prod_{(i,j)\in\operatorname{Inv}(w)}
\left(1-\operatorname{coeff}\bigl(\chi_{ij},v,n(\nu_i-\nu_j)\bigr)\right)
\]
agrees there with an entire scalar function of \(\nu\).

`kpFinitePlaceStarIntegralNormalization` realizes the given section as a scalar section of a local principal series via the finite-place cover isomorphism. The star extension property identifies the central character on the local power center. `kpFinitePlaceIntertwiningNormalization` then gives convergence and entire continuation in the scalar model. The two coordinate comparisons transport first to the lifted unipotent radical and then to the adelic local inversion coordinates, using the same Haar measure.

The continuation is derived from the finite-place rationality result of Kazhdan and Patterson, *Metaplectic forms* (1984), Proposition I.2.3(b) and the continuation on printed p. 66. The adelic coordinate comparison expresses this result for the local factors of the adelic intertwining integral discussed on printed pp. 109–112.
