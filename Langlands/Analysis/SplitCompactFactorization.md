# Haar coordinates for a split quotient and compact factor

`SplitCompactFactorization Q L π` records a closed subgroup `Q`, a compact subgroup `L`, a factorization `G = Q L`, a continuous homomorphism `π` from `Q` to an additive normed group `E` written multiplicatively and a continuous homomorphic section `s`. The aim is to separate the real variables used in Fourier analysis of compact induction while retaining their usual volume measure.

In a topological group the map `(z,t) ↦ s(t)z` is a homeomorphism from `ker π × E` to `Q`. The proof of `product_apply` uses the complement-first homeomorphism for a split group, after interchanging the factors. The composite with the inclusion of `Q` into `G` is proper since `Q` is closed.

For a second countable locally compact Hausdorff group with its Borel structure, take `E` to be a finite-dimensional real inner product space with Borel sets. `haar_product` applies `isHaarMeasure_map_complementFirst` to show that left Haar on the kernel times volume maps to left Haar on `Q`, for an s-finite kernel Haar measure. In these coordinates left translation acts by a translation of `t` and a left translation of `z` depending on `t`. This explains the order of the factors in the product.

Given left Haar measures on `G` and `L`, `exists_coordinates` constructs a left Haar measure on `ker π` for which `(k,z,t) ↦ s(t) z k` pushes the product of the compact, kernel and volume measures to the given measure on `G`. The positive constant from `CompactFactorization.exists_pos_eq_smul_map_mul_prod` is absorbed into the kernel Haar measure. The resulting `CompactInductionCoordinates` uses the inclusion for its compact variable. The factorization need not be unique.
