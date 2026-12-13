# Local laws for the initial Whittaker tensor

This verification supplies the transformation laws needed for the restricted product in the proof of Kazhdan–Patterson, *Metaplectic forms*, Theorem II.3.1. The finite factors have the prescribed test-family invariance and the torus and upper-unipotent laws at parameter zero. At each complex place the factor is the genuine extension of a principal-series function with diagonal character obtained from the inducing character.

* `kpGenuineExtension_rankTwo_upper_mul` identifies the canonical local upper lift with the complex splitting. After mapping the upper unipotent matrix to the complex group, invariance follows by comparing the principal-series law with its specialization at the identity.
* `kpGenuineExtension_rankTwo_torus_mul` writes a local torus element as a central coefficient times a split diagonal. The weight identity at parameter zero identifies its normalized local character with the product of the coefficient character and the principal-series character.
* `kpRankTwoWhittakerProductFactors_laws` combines these local identities. Restriction to central coefficients gives genuineness. Off any finite set containing the exceptional and infinite places the lifted levels preserve the factors on the right, and normalization there gives the cofinite condition for descent of the restricted product.
