# Archimedean smoothness of the rank-two Whittaker tensor

This gives the smoothness required for the induced section in the rank-two residue argument of Kazhdan–Patterson, *Metaplectic forms*, §II.3.

`smoothFunctions_kpRankTwoComplexEval` pulls a smooth function on the complex general linear group back by a left translate of the component map. In mixed archimedean coordinates the component map is a continuous homomorphism of unit groups, hence smooth by `LinearLieGroup.finiteDimensionalUnitHomSmooth`. Finite products of these functions are smooth by the bilinear multiplication law on the complex numbers.

`isArchimedeanSmooth_kpRankTwoWhittakerTensor` constructs the slice at an arbitrary point represented by a restricted family. Its finite factor is the constant product of the values at the finite components. Each complex factor on the slice is the translated pullback just described times a constant coming from the central character. Near the identity, `eventually_eq_coverMap_kpRankTwoComplexLiftFamily` identifies a purely archimedean translate with the simultaneous split lift, so the restricted product separates into exactly this constant and the smooth product. The smoothness argument uses genuineness and cofinite normalization to descend the product and requires no regularity of the finite factors.
