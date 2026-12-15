# Symmetry of a single pairwise gamma quotient

`Langlands.Endoscopy.Parameter.PairwiseCancellation` develops the reordering step of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, [arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3), Proposition 4.5.2, for nonarchimedean parameters. The proof uses the special case of the comparison in Proposition A.1.2 where the infinitesimal parameters coincide.

`QuadraticWeilLift.conjugateTensorFactor` takes the factor remaining after removal of the Weil epsilon value on a tensor with second variable conjugated. A permutation of the product basis interchanges ordinary tensor factors. For a conjugate tensor, first precompose by the Weil action of the lift and then flip. The twice-conjugated representation is intertwined with the original by the matrix of the lift square. The same inner conjugacy argument on the second factor compares two lifts.

`pairRatio_eq` applies `normalizedGamma_div` to the equality `pair_lambda` of the two infinitesimal parameters and expands the associated tensor parameters. This expresses the ratio entirely in terms of `conjugateTensorFactor`. Thus `pairRatio_comm`, `pairRatio_lift` and `pairRatio_auxiliary` give equalities of functions, independently of parity. They concern the pairwise quotient only, leaving the packet scalar identity separate.
