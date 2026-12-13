# Simultaneous spherical expansions for cyclic induction

`CyclicSpherical.blockExpansion` compares normalized constant terms for two ordered block shapes whose corresponding ranks differ by the induction degree. Start with the two finite tensor expansions from `blockSatakeConcatenation`. The image of the first expansion by the block Hecke maps and the second expansion have equal evaluations at every tuple of Satake characters. Indeed, expand the individual Euler polynomials, then concatenate them. Polynomial expansion commutes with this product, so the ambient Hecke map gives the same evaluation.

To pass from evaluations to equality of functions, replace the Satake characters by arbitrary linear forms one coordinate at a time. With the other forms fixed, the difference is evaluation on a single element of that block's spherical algebra. Satake separation makes this element zero. Point evaluations then give the claimed equality.

`CyclicSpherical.transferConstantTerm` applies this to two linear distributions. Each test on the first side is a finite sum of its determinant-order slices. Distributing the products over those sums on both sides gives the same finite indexing set, so agreement on the tensors of slices and their images suffices. No support condition on the signs of the orders enters this argument.

This argument is an internal step in the spherical trace computation of J.-L. Waldspurger, [*Sur les intégrales orbitales tordues pour les groupes linéaires, un lemme fondamental*](https://doi.org/10.4153/CJM-1991-049-5), VIII.2–3, printed pp. 892–894. The comparison is used in `CyclicInductionSphericalSlopeTrace`.
