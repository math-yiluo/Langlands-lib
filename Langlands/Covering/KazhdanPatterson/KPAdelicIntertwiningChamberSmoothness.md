# Archimedean smoothness of adelic Borel intertwining integrals

`isArchimedeanSmooth_kpNormalizedIntertwining_of_inversions` proves that on the inversion-root convergence set, the normalized Borel intertwining integral of a flat Kazhdan–Patterson inducing section is archimedean smooth. The result holds for each Weyl permutation. With a finite coefficient group, `kpNormalizedIntertwining_mem_kpEisensteinSections_of_inversions` combines this with the finite-level and inducing laws to identify the resulting section for the conjugate character.

The proof uses the domination of all enveloping derivatives by spherical weights, as in `isArchimedeanSmooth_kpNormalizedLongIntertwining`. The inversion-root absolute convergence theorem makes the weight integrable. The Iwasawa weight estimate on right translates over each compact set gives an integrable bound for differentiation in the archimedean directions. Applying `archimedeanSmooth_integral_of_dominated_envelopingDerivatives` to the coordinate integral and removing the Weyl-transformed Iwasawa height proves the first result.

This extends the smooth convergence argument for the long element to all permutations using the spherical bound on the inversion set, the unramified convergence mechanism in [Kazhdan and Patterson, *Metaplectic forms*, §II.1](https://doi.org/10.1007/BF02698866).
