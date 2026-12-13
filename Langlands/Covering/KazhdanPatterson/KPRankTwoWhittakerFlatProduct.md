# Flat deformation of the Whittaker tensor

The product formula in the rank-two residue argument of Kazhdan–Patterson, *Metaplectic forms*, §II.3 uses a single adelic flat family. `flatBorelFamily_eq_kpRankTwoWhittakerProductFactors` reduces its factorization on the entire parameter line to factorization of the section at zero. It assumes the finite test family with its equivariance, the level conjugation and tame separation properties, and a complex flat family at every infinite place.

The initial local factors are one on the lifted levels away from a finite set containing the exceptional and infinite places. Hence `flatBorelFamily_coverMap_eq_finprod` gives the product of those factors times the one-place heights. Comparing factors uses `kpRankTwoWhittakerTestFamily_eq_height_mul` at finite places and `kpGenuineExtension_rankTwo_eq_height_mul` at complex places. The result is pointwise for all lifts in the restricted product and every complex parameter.
