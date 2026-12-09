# Local Gram normalization of additive Haar

Let \(K\) be the completion of \(\mathbf Q\) at a finite place. For a finite-dimensional \(K\)-space with its module topology, a nondegenerate bilinear form \(D\) specifies an additive Haar normalization. In a basis \(b\), the vectors with integral coordinates have mass \(\lvert\det(D(b_i,b_j))\rvert_K^{1/2}\).

`exists_addHaar_localGramNormalization` starts with mass one on the compact open product of the integer rings in the chosen coordinates. It scales that measure by the Gram factor and transports it to the vector space. The determinant Haar character from `LocalModularCharacter.HaarScaleNorm` gives the change in lattice mass under a basis change. The Gram matrix changes by multiplication by the change-of-basis matrix and its transpose, so the square root of its determinant norm changes by the same factor.

For a full integral lattice in a rational vector space, the Gram matrix in each base-changed basis is the entrywise image of the rational Gram matrix. `measure_completedIntegralLattice_eq_finprod_local` applies `finprod_localGramVolumeFactor_sq` to identify the squared product of the local masses with the inverse adelic Gram weight. The adelic normalization gives the same square for the mass of the completed lattice, and injectivity of squaring on the extended nonnegative reals gives equality of the masses.
