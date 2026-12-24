# Proper powers on the adelic linear centre

For a totally complex number field $K$, assume the adelic group $\mathrm{GL}_{r+1}(\mathbb A_K)$ is Hausdorff and locally compact. `KPTraceCentrePowerProperStatement` says that for every positive integer $q$ the power map $z\mapsto z^q$ on its centre is proper. This gives compact support after pulling back a compactly supported test along the central power map in the comparison of central measures.

## Proof

`kpTrace_uniform_level` adapts the compactness argument for restricted products in Mathlib's `Topology.Algebra.RestrictedProduct.TopologicalSpace` to levels open outside a finite set. Cover a compact set by the directed family of sets imposing the open level conditions outside each finite set. A single member covers the compact set.

In `proper_on_centre`, take the coordinate images of a compact set in the centre. Take their inverse images under the power maps on the local centres, which are assumed proper. These compact factors lie in the levels outside a common finite set by the uniform bound and the power criterion for level membership. The resulting compact box bounds the desired inverse image, which is closed. The embedding of the centre into the restricted product is proper because the centre is closed.

`kpTrace_local_centre_pow_proper` uses scalar coordinates. At finite places it applies properness on the multiplicative group of a local field. At complex places it uses surjectivity of powering and the properness lemma for that case. The adelic linear homeomorphism now reduces the result to `proper_on_centre`, with level membership given by `central_pow_integral` away from the exceptional places.
